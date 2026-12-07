# Formalization of `arXiv:2610.10927v1` — *Weakly Quasar-Convex Optimization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Abbas Khademi and
Felipe Lara, *Weakly Quasar-Convex Optimization* (`arXiv:2610.10927v1`).

## Formalization Notes

One minor boundary note was identified while formalizing `arXiv:2610.10927v1`
(`main.tex`).

### 1. Corollary 28(b) (`\label{cor:ppm-complexity}`, `main.tex` lines 1351–1355, `\eqref{eq:complexity-func}`)

- **Source statement (`arXiv:2610.10927v1`, `main.tex` lines 1351–1355)**:
  Under the assumptions of Corollary 27, for any $\varepsilon > 0$, after
  at most
  $$K_{\mathrm{func}}(\varepsilon) = \left\lceil 1 + \frac{2}{-\ln(\tau)} \ln\left(\frac{C}{\varepsilon}\right) \right\rceil$$
  iterations, $h(x^K) - h(\overline{x}) \le \varepsilon$, where
  $C = \left(\frac{\rho}{2} + \frac{1}{\gamma \beta'}(1 + \sqrt{\tau})\right)\|x^0 - \overline{x}\|^2$.
- **Note**:
  In Corollary 27(b) (`main.tex` lines 1296 and 1332), the $R$-linear objective bound
  $h(x^k) - h(\overline{x}) \le C (\sqrt{\tau})^{k - 1}$ holds for $k \ge 1$ ($k \in \mathbb{N}$ in
  the paper's notation $\mathbb{N}_0 = \mathbb{N} \cup \{0\}$), rather than at $k = 0$. When the
  step-size lower bound $\beta'$ is large enough that $C / \sqrt{\tau} < h(x^0) - h(\overline{x})$,
  tolerances $\varepsilon \in [C / \sqrt{\tau}, h(x^0) - h(\overline{x}))$ give
  $K_{\mathrm{func}}(\varepsilon) \le 0$ even though $h(x^0) - h(\overline{x}) > \varepsilon$ prior
  to the first proximal step.
- **Concrete counterexample in Lean (`ProximalPoint.lean`)**:
  `NonsmoothOptimization.exists_ppm_func_complexity_zero_step_counterexample` instantiates
  $h(z) = \|z\|^2$ on `EuclideanSpace ℝ (Fin 1)` with unique minimizer $\overline{x} = 0$,
  $x^0 = e_0 \ne 0$ ($\|x^0 - \overline{x}\| = 1$), $\rho = 0$, $\gamma = 1$, $\mu = 2 > \rho$,
  $\zeta = 2 > 0$, constant step size $\beta_k = \beta' = 12 > 0$, and $\varepsilon = \frac{1}{2} >
  0$. All standing assumptions of Theorem 26 and Corollary 27 hold, with $\tau = \frac{1}{25} \in
  (0, 1)$, $C = \frac{1}{10} > 0$, and $\frac{C}{\varepsilon} = \frac{1}{5} > 0$; the unguarded
  formula evaluates to $1 + \frac{2}{-\ln(1/25)} \ln(1/5) = 0$ so its integer ceiling is
  $K_{\mathrm{func}}(1/2) = 0$, while $h(x^0) - h(0) = 1 > \frac{1}{2} = \varepsilon$ at $K = 0$.
- **Amended statements in Lean (`ProximalPoint.lean`)**:
  1. `NonsmoothOptimization.ppm_value_sub_le_of_ge_ppmFuncComplexity` defines
     `ppmFuncComplexity τ C ε := max 1 ⌈1 + (2 / -Real.log τ) * Real.log (C / ε)⌉₊` (at least one
     proximal step) and proves $(h(x^K)).\mathrm{toReal} - (h(\overline{x})).\mathrm{toReal} \le
     \varepsilon$ for every $\varepsilon > 0$ and every $K \ge \mathrm{ppmFuncComplexity}\,\tau\,C\,\varepsilon$.
  2. `NonsmoothOptimization.ppm_value_sub_le_of_le_ppmRateConst` proves that in the small-tolerance
     regime $0 < \varepsilon \le C$, the unguarded ceiling $K = \lceil 1 + \frac{2}{-\ln(\tau)}
     \ln(C / \varepsilon) \rceil_+$ already satisfies $K \ge 1$, coincides with the integer ceiling
     `Int.ceil`, and achieves $(h(x^K)).\mathrm{toReal} - (h(\overline{x})).\mathrm{toReal} \le
     \varepsilon$.

## Source & Attribution

- **Title**: *Weakly Quasar-Convex Optimization*
- **Authors**: Abbas Khademi and Felipe Lara
- **Copyright**: Copyright © 2026 Abbas Khademi and Felipe Lara (retained under the source license)
- **Source**: [https://arxiv.org/abs/2610.10927](https://arxiv.org/abs/2610.10927) (formalized
  version: `arXiv:2610.10927v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is licensed as-is without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2610.10927*` and the
  accompanying documentation (`README.md`) are an AI-generated formalization adapted
  from the `arXiv:2610.10927v1` LaTeX preprint by translating and proving its definitions, lemmas,
  propositions, theorems, corollaries, and examples in Lean 4. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Scope & Foundations

- **Umbrella module**: `Papers/arxiv_2610_10927.lean` (`Papers.arxiv_2610_10927`)
- **Axiom & coverage status**: Every definition, lemma, proposition, theorem, corollary, and
  separation example in `main.tex` (`arXiv:2610.10927v1`) — including
  results whose proofs are omitted in the preprint (`\label{theo:quasar-sepa}`, and `\label{cor:ppm-complexity}`) — is proved in Lean with standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported
  megatheorems, and zero open-conjecture hypotheses.
- **Reused mathematical foundations**:
  - `Mathlib`: `InnerProductSpace ℝ E`, `EuclideanSpace ℝ (Fin n)`, `PiLp 2`, `ProperSpace E`,
    `ConvexOn`, `QuasiconvexOn`, `StarConvex`, `HasStrictFDerivAt`, `ContDiff`, `gradient`,
    `LowerSemicontinuous`
  - `TauCeti`: `TauCeti.moreauYosida`, `TauCeti.moreauYosidaResolvent`
  - `PaperLib`: `TauCeti.IsProper`, `TauCeti.moreauEnvelope`
    (`PaperLib.Analysis.Variational.MoreauDecomposition`),
    `NonsmoothOptimization.IsWeaklyConvexOn`, `NonsmoothOptimization.IsWeaklyConvex`,
    `NonsmoothOptimization.clarkeGradSet`
    (`PaperLib.Optimization.NonsmoothOptimization.WeakConvexity`),
    `VariationalAnalysis.IsLocallyLipschitzAt`, `VariationalAnalysis.clarkeDirDeriv`,
    `VariationalAnalysis.clarkeSubdiff`, `VariationalAnalysis.clarkeGradSubdiff`
    (`PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`,
    `PaperLib.Optimization.VariationalAnalysis.HilbertClarke`)

## Mathematical Overview

1. **Preliminaries & Generalized Convexity Hierarchy (`Defs.lean`)**:
   - Proves the three-point inner-product identity (`inner_sub_sub_eq_half_norm_sq`) and the affine
     combination squared-norm identity (`norm_affine_combo_sq`), defines extended-real effective
     domains, epigraphs, `argminOn`/`argminUniv`, $\zeta$-sublevel sets, $\mu$-local and global
     quadratic growth (`HasLocalQuadraticGrowth`, `HasERealLocalQuadraticGrowth`,
     `HasERealGlobalQuadraticGrowth`), spurious stationary points, Clarke critical points, and the
     restricted secant inequality (`HasRestrictedSecantIneqOn`).
   - Formalizes $(\rho, \gamma)$-weak quasar-convexity on subsets and globally for both real-valued
     and extended-real-valued functions (`IsWeaklyQuasarConvexOn`, `IsWeaklyQuasarConvex`,
     `IsERealWeaklyQuasarConvexOn`, `IsERealWeaklyQuasarConvex`), proving star-shapedness of
     $\mathrm{dom}(h)$, equivalence with the unconstrained extended-real inequality, and bridges to
     weak star-convexity, quasar-convexity, strong quasar-/star-convexity (including singleton
     `argmin` for $\rho > 0$), star quasiconvexity, convexity, and weak convexity.
   - Defines constrained proximity sets (`proximalSetOn`, `proximalSet`), Moreau envelopes
     (`moreauEnvelopeEReal`, `moreauEnvelopeReal`) with bridges to `TauCeti.moreauYosida` and
     `TauCeti.moreauYosidaResolvent`, proximal residuals (`proximalResidual`), and $Q$-linear and
     $R$-linear convergence (`ConvergesQLinearlyTo`, `ConvergesRLinearlyTo`), proving $Q$-linear
     implies $R$-linear and constructing a separating witness where the converse fails.
2. **Calculus, First-Order Characterizations, RSI & Stationarity (`Calculus.lean`)**:
   - Establishes preservation of weak quasar-convexity under bounded radial–angular products
     (`isWeaklyQuasarConvex_radialAngularProduct`), equivalence with one-dimensional unit-ray
     restrictions (`isWeaklyQuasarConvex_iff_raySlice`), nonnegative linear combinations
     (`isWeaklyQuasarConvex_finset_sum`), equivalence with $\gamma$-quasar-convexity under the
     quadratic shift $g(x) = h(x) + \frac{\gamma \rho}{2(2 - \gamma)}\|x - \overline{x}\|^2$
     (`isWeaklyQuasarConvex_iff_isQuasarConvex_shift`), composition with bounded linear operators
     (`IsWeaklyQuasarConvex.comp_continuousLinearMap`), and exact separability on $L^2$ products
     `PiLp 2` with unchanged $(\rho, \gamma)$ (`isWeaklyQuasarConvex_piLp_sum_iff`).
   - Proves both directions of the Hilbert-space Clarke first-order characterization for locally
     Lipschitz functions on open convex domains and globally (`isWeaklyQuasarConvexOn_iff_clarkeGradSet`,
     `isWeaklyQuasarConvex_iff_clarkeGradSet`) via Hahn–Banach extension and Lebourg's mean value
     theorem, deduces the differentiable characterizations for weak and strong quasar-convexity
     (`isWeaklyQuasarConvex_iff_gradient`, `isStronglyQuasarConvexOn_iff_gradient`), and proves the
     local restricted secant inequality and absence of spurious stationary points on
     $\mathcal{L}_\zeta^h$ under $\mu > \rho$.
3. **Moreau Envelope & Proximity Operator (`MoreauProximal.lean`)**:
   - Proves finiteness, minimizer value agreement, and `argmin` invariance of the Moreau envelope on
     normed spaces (`argminUniv_moreauEnvelopeEReal_eq`, `argminUniv_moreauEnvelopeReal_eq`), and
     proves that $h^\beta$ preserves weak quasar-convexity with modulus
     $\rho_\beta = \frac{(2 - \gamma)\rho}{(2 - \gamma) - \gamma \rho \beta}$ whenever $0 < \beta$
     and $\gamma \rho \beta < 2 - \gamma$ (`IsERealWeaklyQuasarConvex.moreauEnvelopeReal`), together
     with the step-size range comparison $\frac{1}{\rho} \le \frac{2 - \gamma}{\gamma \rho}$.
   - Proves $2$-supercoercivity of $\Phi(y) = h(y) + \frac{1}{2\beta}\|x - y\|^2$
     (`liminf_proximalObjective_div_norm_sq_ge`), nonemptiness and compactness of
     $\mathrm{Prox}_{\beta h}(\mathcal{K}, x)$ in proper spaces (`nonempty_and_isCompact_proximalSetOn`),
     the proximal variational inequality (`sub_le_inner_add_sq_of_mem_proximalSetOn_general`),
     sufficient decrease, and the radial bound $\|x^* - \overline{x}\| \le
     \frac{1}{\sqrt{1 - \gamma \beta \rho}}\|z - \overline{x}\|$.
4. **Separation Examples & Planar Application Objective (`Examples.lean`)**:
   - Formalizes the sextic polynomial $h(x) = x^6 - 2x^4 + \frac{11}{10}x^2$ (`sexticWQCExample`),
     proving $(\frac{5}{2}, \frac{1}{2})$-weak quasar-convexity via its degree-$6$ Bernstein
     expansion and refuting $\gamma$-quasar-convexity for every $\gamma \in (0, 1]$.
   - Formalizes the planar cone witness $h$ on $\mathcal{A} \subseteq \mathbb{R}^2$
     (`strictlyLargeExample`), the $C^1$ radial piecewise-quadratic witness $\varphi$ with $\mu = 2
     > \frac{1}{4} = \rho$ (`radialQGExample`), and the four-sector planar function $H:
     \mathbb{R}^2 \to \mathbb{R}$ (`ppmApplicationExample`), proving continuity, unique global
     minimizer $(0, 0)$, $(\frac{1}{2}, 1)$-weak quasar-convexity, $1$-local quadratic growth on
     $\mathcal{L}_\zeta^H(\mathbb{R}^2, 0)$ for all $\zeta \in (0, 1)$, and simultaneous failure of
     weak convexity, quasiconvexity, star quasiconvexity, and quasar-convexity for every modulus.
5. **Proximal Point Convergence, Residual Complexity & Perturbations (`ProximalPoint.lean`)**:
   - Proves well-posedness and monotone objective descent of PPM trajectories, linear convergence
     under local quadratic growth $\mu > \rho$ (`ppm_linear_convergence`), $Q$-linear iterate
     convergence and $R$-linear objective convergence with factor
     $\sqrt{\tau} = (1 + (\mu - \rho)\gamma\beta')^{-1/2}$ (`ppm_convergesQLinearlyTo`,
     `ppm_value_sub_le_rLinear`), logarithmic iteration complexity (`ppmIterComplexity`,
     `ppmFuncComplexity`), the proximal-PL inequality (`proximal_pl_inequality`), online residual
     rates and complexity (`ppm_proximalResidual_norm_le`, `ppmResidualComplexity`), quadratic
     perturbation invariance (`quadratic_perturbation_preserves_wqc_and_lqg`), and end-to-end PPM
     convergence on `ppmApplicationExample` (`ppm_convergence_ppmApplicationExample`,
     `exists_nontrivial_ppm_convergence_ppmApplicationExample`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Identities `\label{id:3points}`, `\label{iden:1}` (`ll. 185–191`) | `Defs.lean` | `inner_sub_sub_eq_half_norm_sq`, `norm_affine_combo_sq` |
| Sec. 2, Domain, QG `\label{eq:QG}`, stationarity (`ll. 195–211`) | `Defs.lean` | `effectiveDom`, `realEpigraph`, `argminOn`, `argminUniv`, `zetaSublevel`, `erealZetaSublevel`, `HasLocalQuadraticGrowth`, `HasERealLocalQuadraticGrowth`, `HasERealGlobalQuadraticGrowth`, `IsSpuriousStationaryPt` |
| Sec. 2, Strong star-/quasar-convexity & `\label{char:qconvex}` (`ll. 216–239`) | `Defs.lean`, `Calculus.lean` | `IsStronglyStarConvexOn`, `IsStronglyQuasarConvexOn`, `IsERealStronglyQuasarConvex.argminUniv_eq_singleton`, `isStronglyQuasarConvexOn_iff_gradient` |
| Sec. 2, Prox, Moreau, Clarke `\label{prop:direc}`, Def. 1 `\label{def:q-r-linear}` (`ll. 241–282`) | `Defs.lean` | `proximalSetOn`, `proximalSet`, `moreauEnvelopeEReal`, `moreauEnvelopeReal`, `IsClarkeCriticalPt`, `exists_mem_clarkeGradSet_inner_eq`, `ConvergesQLinearlyTo`, `ConvergesRLinearlyTo`, `ConvergesQLinearlyTo.convergesRLinearlyTo`, `exists_convergesRLinearlyTo_not_convergesQLinearlyTo` |
| Sec. 3, Def. 2 `\label{def:wquasar-convex}`, `\label{eq:swconvex}` & hierarchy (`ll. 296–322`) | `Defs.lean` | `IsWeaklyQuasarConvexOn`, `IsWeaklyQuasarConvex`, `IsERealWeaklyQuasarConvex`, `IsERealWeaklyQuasarConvex.starConvex_effectiveDom`, `isERealWeaklyQuasarConvex_iff_forall_ereal`, `IsWeaklyStarConvex`, `IsQuasarConvex`, `ConvexOn.isQuasarConvexOn`, `IsWeaklyConvexOn.isWeaklyQuasarConvexOn` |
| Sec. 3, Example 3 `\label{example:02}` (`ll. 330–447`) | `Examples.lean` | `sexticWQCExample`, `argminUniv_sexticWQCExample`, `tendsto_sexticWQCExample_atTop`, `isWeaklyQuasarConvex_sexticWQCExample`, `not_isQuasarConvex_sexticWQCExample` |
| Sec. 3, Prop. 4 `\label{prop:wqcx-radial}` (`ll. 455–500`) | `Calculus.lean` | `radialAngularProduct`, `isWeaklyQuasarConvex_radialAngularProduct` |
| Sec. 3, Example 5 `\label{exam:large}` (`ll. 506–567`) | `Examples.lean` | `cuspAngularProfile`, `strictlyLargeCone`, `strictlyLargeExample`, `argminOn_strictlyLargeExample`, `continuousAt_strictlyLargeExample_zero`, `isWeaklyQuasarConvexOn_strictlyLargeExample`, `not_isWeaklyConvexOn_strictlyLargeExample`, `not_quasiconvexOn_strictlyLargeExample`, `not_isStarQuasiconvexOn_strictlyLargeExample`, `not_isQuasarConvexOn_strictlyLargeExample` |
| Sec. 3.1, Prop. 6 `\label{prop:quasar-ray}` (`ll. 580–626`) | `Calculus.lean` | `raySlice`, `isWeaklyQuasarConvex_iff_raySlice`, `isWeaklyQuasarConvex_iff_raySlice_ineq` |
| Sec. 3.1, Prop. 7 `\label{prop:quasar-sum}` (`ll. 633–650`) | `Calculus.lean` | `isWeaklyQuasarConvex_finset_sum`, `isWeaklyQuasarConvex_sum_fin` |
| Sec. 3.1, Prop. 8 `\label{prop:weak-quasar-shift}` (`ll. 660–707`) | `Calculus.lean` | `quasarQuadraticShift`, `isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift`, `isWeaklyQuasarConvex_iff_isQuasarConvex_shift` |
| Sec. 3.1, Prop. 9 `\label{prop:quasar-composition}` (`ll. 717–740`) | `Calculus.lean` | `IsWeaklyQuasarConvex.comp_continuousLinearMap`, `IsWeaklyQuasarConvex.comp_linearMap` |
| Sec. 3.1, Prop. 10 `\label{theo:quasar-sepa}` (`ll. 759–765`) | `Calculus.lean` | `isWeaklyQuasarConvex_piLp_sum_iff` |
| Sec. 3.1, Prop. 11 `\label{theo:char}` & Cor. 12 `\label{cor:star-first_order}` (`ll. 776–795`) | `Calculus.lean` | `isWeaklyQuasarConvexOn_iff_clarkeGradSet`, `isWeaklyQuasarConvex_iff_clarkeGradSet`, `isWeaklyQuasarConvexOn_iff_gradient`, `isWeaklyQuasarConvex_iff_gradient`, `isWeaklyQuasarConvex_iff_gradient_of_contDiff` |
| Sec. 3.1, Prop. 13 `\label{prop:no_spurious_stationary_points}`, Rem. 14, Prop. 15 `\label{prop:LQG_WQC_implies_RSI}` (`ll. 805–862`) | `Calculus.lean` | `not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth`, `IsStronglyQuasarConvex.quadraticGrowth`, `IsStronglyQuasarConvex.hasRestrictedSecantIneqOn`, `hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth` |
| Sec. 3.2, Lemma 16 `\label{lem:moreau-argmin}`, Thm. 17 `\label{prop:moreau-structural}`, Rem. 18 `\label{rem:beta-range}` (`ll. 877–988`) | `MoreauProximal.lean` | `moreauEnvelopeEReal_ne_bot`, `moreauEnvelopeEReal_ne_top`, `moreauEnvelopeEReal_eq_at_argmin`, `argminUniv_moreauEnvelopeEReal_eq`, `argminUniv_moreauEnvelopeReal_eq`, `moreauWeakModulus`, `IsERealWeaklyQuasarConvex.moreauEnvelopeReal`, `IsERealWeaklyQuasarConvex.moreauEnvelopeEReal`, `inv_le_two_sub_div_mul`, `moreauWeakModulus_le_div_one_sub` |
| Sec. 3.3, Lemma 19 `\label{coercivity:2}` & Cor. 21 `\label{prox:nonempty}` (`ll. 1002–1040`) | `MoreauProximal.lean` | `proximalObjective_ge_at_argmin`, `liminf_proximalObjective_div_norm_sq_ge`, `nonempty_and_isCompact_proximalSetOn`, `nonempty_and_isCompact_proximalSet`, `nonempty_and_isCompact_proximalSetOn_of_wqc` |
| Sec. 3.3, Prop. 22 `\label{prop:quasar-prox-char}` & Prop. 23 `\label{prop:quasar-prox-descent}` (`ll. 1048–1125`) | `MoreauProximal.lean` | `sub_le_inner_add_sq_of_mem_proximalSetOn_general`, `prox_descent_ereal`, `prox_descent_toReal`, `norm_sub_le_div_sqrt_of_mem_proximalSetOn` |
| Sec. 4, Alg. 1 `\label{Alg: PPM}`, Lemma 24 `\label{prop:ppm-descent}`, Prop. 25 `\label{Prop: 1}` (`ll. 1148–1204`) | `MoreauProximal.lean`, `ProximalPoint.lean` | `IsPPMTrajectory`, `exists_isPPMTrajectory`, `IsPPMTrajectory.step_descent_ereal`, `IsPPMTrajectory.antitone_ereal`, `ppm_constrained_prox_char` |
| Sec. 4, Thm. 26 `\label{thm:ppm-linear}` & Cor. 27 `\label{cor:ppm-rates}` (`ll. 1213–1335`) | `ProximalPoint.lean` | `ppmContractionFactor`, `ppm_mem_erealZetaSublevel`, `ppm_norm_sub_sq_step_le`, `ppm_norm_sub_sq_le_pow`, `ppm_tendsto_ereal`, `ppm_linear_convergence`, `ppmRateConst`, `ppm_norm_sub_le_sqrt`, `ppm_convergesQLinearlyTo`, `ppm_value_sub_le_rLinear`, `ppm_values_convergesRLinearlyTo` |
| Sec. 4, Cor. 28 `\label{cor:ppm-complexity}` (`ll. 1342–1358`) | `ProximalPoint.lean` | `ppmIterComplexity`, `ppm_norm_sub_le_of_ge_ppmIterComplexity`, `ppmFuncComplexity`, `ppm_value_sub_le_of_ge_ppmFuncComplexity`, `ppm_value_sub_le_of_le_ppmRateConst`, `exists_ppm_func_complexity_zero_step_counterexample` |
| Sec. 4.1, Def. 30 `\label{def:prox-residual}`, Prop. 31 `\label{prop:prox-PL}`, Cor. 32 `\label{cor:ppm-residual-rate}`, Cor. 33 `\label{cor:ppm-residual-complexity}` (`ll. 1377–1468`) | `Defs.lean`, `ProximalPoint.lean` | `proximalResidual`, `proximal_pl_inequality`, `ppm_proximalResidual_norm_le`, `ppmResidualComplexity`, `ppm_proximalResidual_norm_le_of_ge_ppmResidualComplexity`, `ppm_next_value_sub_le_of_proximalResidual_norm_le` |
| Sec. 4.1, Lemma 35 `\label{lem:quadratic-perturbation}` (`ll. 1478–1521`) | `ProximalPoint.lean` | `erealQuadraticPerturbation`, `quadraticPerturbationModulus`, `quadratic_perturbation_preserves_wqc_and_lqg`, `quadratic_perturbation_preserves_wqc_and_lqg_real` |
| Sec. 4.1, Example 37 `\label{exam:qg-radial}` & Example 38 `\label{exam:qg-application}` (`ll. 1535–1622`) | `Examples.lean`, `ProximalPoint.lean` | `radialQGExample`, `contDiff_radialQGExample`, `isWeaklyConvex_radialQGExample`, `hasLocalQuadraticGrowth_radialQGExample`, `ppmApplicationExample`, `isWeaklyQuasarConvex_ppmApplicationExample`, `hasLocalQuadraticGrowth_ppmApplicationExample`, `ppm_convergence_ppmApplicationExample`, `exists_nontrivial_ppm_convergence_ppmApplicationExample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2610_10927/Defs.lean` | 1,064 |
| `Papers/arxiv_2610_10927/Calculus.lean` | 1,395 |
| `Papers/arxiv_2610_10927/MoreauProximal.lean` | 991 |
| `Papers/arxiv_2610_10927/Examples.lean` | 1,343 |
| `Papers/arxiv_2610_10927/ProximalPoint.lean` | 1,482 |
| `Papers/arxiv_2610_10927.lean` | 152 |
| **Total (`Papers/arxiv-2610.10927*`)** | **6,427** |
