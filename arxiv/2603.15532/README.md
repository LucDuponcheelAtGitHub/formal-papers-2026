# Formalization of `arXiv:2603.15532v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Phi-Dung Hoang and Hong-Duc Nguyen**, *"On the separation Łojasiewicz exponents of real analytic sets in the real plane"*, `arXiv:2603.15532v2` (submitted `2026-03-17`; compiled source `Separation_Loj_8.tex`, lines `1–533` stopping at `\end{document}`).

## Source & Attribution

- **Title**: *On the separation Łojasiewicz exponents of real analytic sets in the real plane*
- **Author(s)**: Phi Dung Hoang, Hong Duc Nguyen
- **Copyright**: Copyright © 2026 Phi Dung Hoang, Hong Duc Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15532 (`arXiv:2603.15532v2`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Proof Architecture

- **Canonical carriers & namespaces**: All paper-specific declarations live strictly inside `namespace Papers.arxiv_2603_15532` and use `TauCeti.puiseuxField ℂ`, `TauCeti.puiseuxField ℝ`, `AnalyticAt.exists_weierstrassPreparation_real`, `Real.IsPuiseuxAtZero`, `EuclideanSpace ℝ (Fin 2)`, `Metric.infDist`, and `MvPolynomial (Fin 2) ℝ`.
- **Section 4 (Theorem 4.1) proof architecture**: `EffectiveSeparation.lean` formalizes the paper's subset case (`effective_separation_of_subset`) and Kurdyka–Spodzieja reduction from a classical planar Łojasiewicz inequality on $F = f^2 + g^2$ (`effective_separation_of_classical_bound`), together with direct instantiations. To establish Theorem 4.1 (`effective_separation`, `separationLojasiewiczExp_polyEval2D_le`) unconditionally, `PolyShear.lean`, `ResultantOrderBounds.lean`, and `EffectiveSeparationBound.lean` apply a generic bi-Lipschitz linear shear to put $f, g$ into mini-regular coordinates, bound pairwise Puiseux-root contact orders via Sylvester resultants by $d^2$, invoke Theorem 3.1 (`hasSeparationLojasiewiczBound_iff_max`) on both half-planes to obtain the sharper quadratic bound $\mathscr{L}(V_f, V_g) \le d^2$ (`effective_separation_quadratic`), and conclude $\mathscr{L}(V_f, V_g) \le \frac{(2d - 1)^2 + 1}{2}$ from $d^2 \le \frac{(2d - 1)^2 + 1}{2}$ for all $d \ge 1$.
- **Generalization in Theorem 3.1**: Rather than restricting $f$ and $g$ to be reduced of a common mini-regularity order $m$, `separation_theorem` (`CurveSelection.lean`) and its supporting lemmas take independent mini-regularity orders `(hf : IsMiniRegularInX f m_f)` and `(hg : IsMiniRegularInX g m_g)` without assuming reducedness, evaluating the denominator distance in Equation (11) directly against `realPuiseuxRoots f ∩ realPuiseuxRoots g` (proved locally equivalent to $V_f \cap V_g$ in `WeierstrassDistance.lean`).
- **Formalization notes**: Two mathematical discrepancies in `Separation_Loj_8.tex` (Lemma 2.2(ii) at lines 190–194, and the inclusion $\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$ in Definition 2.6 at line 264) are verified with compiling counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes).

## Mathematical Overview & Module Structure

1. **`Papers/arxiv-2603.15532/PuiseuxApprox.lean`** — *Subsection 2.2 (Approximations of Puiseux series)*:
   - Order `puiseuxOrder`, coefficient extraction `puiseuxCoeff`, complex conjugation `conjPuiseux`, and reality predicate `IsRealPuiseux` on `PuiseuxSeries := TauCeti.puiseuxField ℂ`.
   - Strict truncation `truncLt`, $\rho$-approximation `rhoApprox` (Definition 2.4), first non-real exponent `firstNonRealExp`, real approximation `realApprox` (Equation (4)), Remark 2.5 (`realApprox_eq_rhoApprox_of_not_isRealPuiseux`), and pair approximation `pairApprox` / `IsRealPairApprox` (Definition 2.6).
   - Finite approximation families $\mathcal{V}_{\mathbb{R}}$ (`realApproxFinset`) and $\mathcal{V}_a$ (`realPairApproxFinset`), sharp non-real root inclusion (`realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux`), and Example 2.7 (`example_pairApprox_seven_halves`, $\alpha = 7/2$).
2. **`Papers/arxiv-2603.15532/NewtonDiagram.lean`** — *Subsection 2.1 (Newton polygons relative to an arc & Algorithm 2.1)*:
   - Euclidean plane distance `setDist`, zero loci `zeroLocus2D`, bivariate Taylor coefficients `taylorCoeff2D`, mini-regularity `IsMiniRegularInX`, Puiseux substitution `substPuiseux`, roots `IsRootPuiseux` / `IsRealRootPuiseux`, and shifted expansion `shiftSeries`.
   - Newton diagram `newtonDiagram`, polyhedron `newtonPolyhedron`, polygon `newtonPolygon`, first Newton edge slope `newtonEdgeSlope` ($\tan\theta_{E_1}$), edge polynomial `newtonEdgePoly` ($\mathcal{E}_{E_1}$), and Algorithm 2.1 sliding steps `slidingStep` / `IsSlidingSequence`.
3. **`Papers/arxiv-2603.15532/NewtonSliding.lean`** — *Subsection 2.1 (Lemma 2.1)*:
   - Leading-term extraction `pow_single_add_spec` and Lemma 2.1 (`lemma_sliding_part1`, `lemma_sliding_part2`): invariance of $\mathrm{ord}\,f(\phi(y), y)$ and $\mathbb{P}(f, \phi)$ when $\tan\theta_{E_1} < \rho$ or ($\tan\theta_{E_1} = \rho$ and $\mathcal{E}_{E_1}(c) \ne 0$), and strict order increase when $\tan\theta_{E_1} = \rho$ and $\mathcal{E}_{E_1}(c) = 0$.
4. **`Papers/arxiv-2603.15532/DistantSliding.lean`** — *Subsection 2.1 (Equation (3) & Lemma 2.2)*:
   - Order of distance `orderDist` (Equation (3)), Lemma 2.2(i) (`lemma_distant_sliding_part1`), sharp repaired Lemma 2.2(ii) (`lemma_distant_sliding_part2_sharp`), and counterexample `errata_lemma_distant_sliding_counterexample`.
5. **`Papers/arxiv-2603.15532/ArcDistance.lean`** — *Subsection 2.1 (Euclidean metric API & Lemma 2.3)*:
   - Metric space API for `euclidPt` / `setDist`, asymptotic order `HasPuiseuxOrderAsymptotic`, no-real-roots case `lemma_distance_no_real_roots`, and Weierstrass-factorized Lemma 2.3 (`lemma_distance_weierstrass_roots`, `lemma_distance`).
6. **`Papers/arxiv-2603.15532/EffectiveSeparation.lean`** — *Section 1 (Equation (1)) & Section 4 preliminaries*:
   - Separation Łojasiewicz inequality `HasSeparationLojasiewiczBound` (Equation (1)), separation Łojasiewicz exponent `separationLojasiewiczExp` ($\mathscr{L}(A, B)$), classical bound `HasClassicalLojasiewiczBound`, and $V_{f^2 + g^2} = V_f \cap V_g$ (`zeroLocus2D_sum_sq_eq_inter`).
   - Subset case `effective_separation_of_subset`, Kurdyka–Spodzieja reduction `effective_separation_of_classical_bound`, degree-zero vanishing lemma `eq_zero_of_totalDegree_le_zero`, and direct instantiations (`effective_separation_linear_axes`, `effective_separation_parabola_line`).
7. **`Papers/arxiv-2603.15532/SeparationExponent.lean`** — *Section 3 (Product rules & Newton edge slopes)*:
   - Leibniz rule `taylorCoeff2D_mul`, `IsMiniRegularInX.mul`, `shiftSeries_mul`, `substPuiseux_mul`, Equation (12) (`min_newtonEdgeSlope_ge_of_dvd`), `newtonEdgeSlope_mul`, and `newtonEdgePoly_mul_of_slope_eq`.
8. **`Papers/arxiv-2603.15532/WeierstrassPrep.lean`** — *Real Weierstrass preparation & Newton–Puiseux root finsets*:
   - Real Weierstrass factorization (`exists_weierstrass_factorization_of_isMiniRegularInX`), algebraic closure extraction of `puiseuxRoots` and `realPuiseuxRoots`, `1 ≤ puiseuxOrder` lower bounds, `puiseuxRoots_mul`, sliding root existence `exists_sliding_puiseuxRoot`, Equation (5) (`realApprox_eq_add_single_of_sliding_im_ne_zero`, `realApprox_eq_psi_add_single_of_sliding_im_ne_zero`), and `IsMiniRegularInX.reflectY`.
9. **`Papers/arxiv-2603.15532/ConvergentPuiseux.lean`** — *Convergent real Puiseux subfield & root branches*:
   - Real-closedness of convergent real Puiseux germs (`Real.IsPuiseuxAtZero`), local root bijection `exists_convergent_real_roots_monicOfCoeff`, `HasPuiseuxOrderAsymptotic`, and uniform Lipschitz bounds near $0^+$.
10. **`Papers/arxiv-2603.15532/WeierstrassDistance.lean`** — *Weierstrass box extraction, unconditional Lemma 2.3 & two-sector bounds*:
    - `exists_miniRegular_weierstrass_box`, `exists_joint_miniRegular_weierstrass_box`, unconditional Lemma 2.3 (`lemma_distance_miniRegular`, `lemma_distance_inter_miniRegular`), reflection invariance `hasSeparationLojasiewiczBound_comp_neg_snd_iff`, arc ratio lower bound `puiseux_ratio_le_of_hasSeparationLojasiewiczBound`, and pointwise sector bound `hasSeparationLojasiewiczBound_of_root_ratios`.
11. **`Papers/arxiv-2603.15532/SeparationFormula.lean`** — *Section 3 (Equations (11)–(12), generic invariance & Lemma 3.2)*:
    - Arc exponent $\ell(\phi)$ (`arcSeparationExp`), generic formulas $\mathscr{L}_+$ (`separationExpPlus`, `separationLojasiewiczPlus`) and $\mathscr{L}_-$ (`separationExpMinus`, `separationLojasiewiczMinus`), exceptional set `badGenericCoeffs`, cofinite constancy `eventually_cofinite_separationExpPlus_eq`, sliding existence and convergence (`IsSlidingSequence.exists_of_init`, `IsSlidingSequence.isRootPuiseux_slidingLimit`), single-branch root bounds, and Lemma 3.2 (`lemma_claim1`).
12. **`Papers/arxiv-2603.15532/SeparationTheorem.lean`** — *Section 3 (Claims 3.1–3.2 & Puiseux-arc sharpness)*:
    - Claim 3.1 (`claim4_arcSeparationExp_step_ge`), Claim 3.2 (`claim3_step_slope_and_unique_real_root`), greedy contradiction upper bound `arcSeparationExp_le_separationLojasiewiczPlus`, convergent realization of generic pair approximations `realPairApproxFinset_generic_convergent`, and `puiseuxSeparationExp_eq_max`.
13. **`Papers/arxiv-2603.15532/CurveSelection.lean`** — *Section 2.1 (Lemma 2.2 specializations) & Section 3 (Theorem 3.1 & Puiseux Eq. (10))*:
    - `lemma_distant_sliding_part1_miniRegular`, `lemma_distant_sliding_part2_of_gt_psi`, `arc_separation_asymptotic`, `arc_separation_asymptotic_reflectY`, `hasSeparationLojasiewiczBound_iff_max`, Theorem 3.1 (`separation_theorem`), and Puiseux-arc Equation (10) (`separationLojasiewiczExp_eq_sSup_puiseux_arcs`).
14. **`Papers/arxiv-2603.15532/AnalyticCurveAsymptotic.lean`** — *Section 3 (Analytic-curve separation asymptotics)*:
    - Exterior cone bound `exists_exterior_cone_asymptotic` and full real-analytic curve asymptotic `analytic_curve_separation_asymptotic` along any real-analytic germ $\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ not eventually in $V_f \cap V_g$.
15. **`Papers/arxiv-2603.15532/AnalyticCurveSelection.lean`** — *Section 3 (Equation (10) over real-analytic curves)*:
    - `analyticCurveExps` and Equation (10) (`separationLojasiewiczExp_eq_sSup_analytic_arcs`), proving $\mathscr{L}(V_f, V_g) = \sup_\gamma \ell(\gamma)$ over all real-analytic arcs passing through $(0, 0)$ outside $V_f \cap V_g$.
16. **`Papers/arxiv-2603.15532/SeparationExamples.lean`** — *Concrete examples & Definition 2.6 counterexample*:
    - `errata_realApprox_subset_realPairApprox_counterexample` for $f(x, y) = x(x - y)$, coprime cusp–parabola computation `example_cusp_parabola_separationExp` ($\mathscr{L}_+ = 3/2$, $\mathscr{L}_- = 1$, $\mathscr{L} = 3/2$), and non-coprime tangent computation `example_noncoprime_tangent_separationExp` ($\mathscr{L}_+ = \mathscr{L}_- = \mathscr{L} = 5/2$).
17. **`Papers/arxiv-2603.15532/PolyShear.lean`** — *Section 4 (Linear shear coordinates, mini-regularity & bi-Lipschitz invariance)*:
    - Symmetry `HasSeparationLojasiewiczBound.symm`, zero-polynomial cases `effective_separation_of_left_zero` / `effective_separation_of_right_zero`, shear and reflection endomorphisms `shearPoly` / `reflectYPoly`, bivariate polynomial analyticity and Taylor coefficients (`analyticAt_polyEval2D`, `taylorCoeff2D_polyEval2D`), simultaneous generic shear to mini-regularity (`exists_shear_isMiniRegularInX`), and bi-Lipschitz invariance (`hasSeparationLojasiewiczBound_of_shear`).
18. **`Papers/arxiv-2603.15532/ResultantOrderBounds.lean`** — *Section 4 (Sylvester resultant contact-order bounds & $\mathscr{L}_+ \le d^2$)*:
    - Bivariate-to-iterated polynomial conversion `mvToPolyXY`, total-degree preservation under factorization over $\mathbb{C}[y][x]$, resultant degree and valuation bounds (`puiseuxOrder_sub_le_mul_of_roots`), and the half-plane quadratic bound `separationLojasiewiczPlus_polyEval2D_le`.
19. **`Papers/arxiv-2603.15532/EffectiveSeparationBound.lean`** — *Section 4 (Theorem 4.1)*:
    - Reflected half-plane bound `separationLojasiewiczMinus_polyEval2D_le`, sharp quadratic bound `effective_separation_quadratic` / `separationLojasiewiczExp_polyEval2D_le_sq`, and Theorem 4.1 (`effective_separation`, `separationLojasiewiczExp_polyEval2D_le`) under standard Lean axioms.
20. **`Papers/arxiv-2603.15532.lean`** — Public umbrella importing and re-exporting all 19 submodules above.

## Formalization Notes

All line references below refer to the compiled LaTeX source `Separation_Loj_8.tex` for `arXiv:2603.15532v2` (submitted `2026-03-17`, up to `\end{document}` at line `533`).

### 1. Lemma 2.2(ii) (lines 186–196): Reversed Hypothesis & Genericity Condition

- **Source statement (`Separation_Loj_8.tex`, lines 187–194)**:
  Let $\psi(y) = \phi(y) + c y^\rho + o(\rho)$ with $c \in \mathbb{R}$, $\rho \in \mathbb{Q}_{>0}$, and $\mathrm{ord}(o(\rho)) > \rho$. The source states:
  1. $\mathrm{ord}\,d(\phi, V_f) \le \tan\theta_{E_1}$;
  2. *"Suppose that $\rho > \mathrm{ord}\,d(\psi, V_f)$, or $\rho \ge \mathrm{ord}\,d(\psi, V_f)$ and $c$ is generic. Then $\mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}\,d(\phi, V_f)$."*

- **Mathematical issue**:
  1. While the strict disjunct $\rho > \mathrm{ord}\,d(\psi, V_f)$ holds unconditionally (formalized in `Papers/arxiv-2603.15532/CurveSelection.lean`, `lemma_distant_sliding_part2_of_gt_psi`), the second disjunct imposes $\rho \ge \mathrm{ord}\,d(\psi, V_f)$ on the perturbed arc $\psi$ instead of $\rho \ge \mathrm{ord}\,d(\phi, V_f)$ on the original arc $\phi$. When $\mathrm{ord}\,d(\phi, V_f) < \rho \le \mathrm{ord}\,d(\psi, V_f)$, adding $c y^\rho$ shifts the arc closer to a root of $f$ and strictly changes $\mathrm{ord}\,d(-, V_f)$, even for generic $c \ne 0$.
  2. In the boundary case $\rho = \mathrm{ord}\,d(\phi, V_f)$, the parameter $c$ must specifically avoid the finite set $\{\mathrm{coeff}_\rho(\beta - \phi) : \beta \in \mathrm{Root}_{\mathbb{R}}(f)\}$ so that $c y^\rho$ does not cancel the leading term of $\phi - \beta$.

- **Explicit counterexample (`Papers.arxiv_2603_15532.errata_lemma_distant_sliding_counterexample` in `Papers/arxiv-2603.15532/DistantSliding.lean`)**:
  Take $f(x, y) = x$ (mini-regular in $x$ of order $1$, unique real Newton–Puiseux root $\beta(y) = 0$), $\phi(y) = y^2$ (not a root of $f = 0$), $\rho = 1$, $c \ne 0$, and $\psi(y) = \phi(y) + c y^1 = c y + y^2$. Then $\mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}(c y + y^2) = 1 \le \rho$ holds for every generic $c \ne 0$, yet $\mathrm{ord}\,d(\psi, V_f) = 1 \ne 2 = \mathrm{ord}(y^2) = \mathrm{ord}\,d(\phi, V_f)$.

- **Repairs formalized**:
  - `lemma_distant_sliding_part2_of_gt_psi` (`Papers/arxiv-2603.15532/CurveSelection.lean`): proves the first disjunct $\rho > \mathrm{ord}\,d(\psi, V_f) \implies \mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}\,d(\phi, V_f)$ without additional assumptions.
  - `lemma_distant_sliding_part2_sharp` (`Papers/arxiv-2603.15532/DistantSliding.lean`): proves $\mathrm{ord}\,d(\psi, V_f) = \mathrm{ord}\,d(\phi, V_f)$ under the corrected condition that either $\rho > \mathrm{ord}\,d(\phi, V_f)$, or ($\rho = \mathrm{ord}\,d(\phi, V_f)$ and $c \ne \mathrm{coeff}_\rho(\beta - \phi)$ for all real roots $\beta$). Subsequent Section 3 proofs (`orderDist_add_single_eq_of_le`, `orderDist_truncLt_add_single_eq_of_le` in `SeparationFormula.lean`, and `claim4_arcSeparationExp_step_ge` in `SeparationTheorem.lean`) invoke only these sharp forms.

### 2. Definition 2.6 (line 264): Inclusion $\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$

- **Source statement (`Separation_Loj_8.tex`, line 264)**:
  For a mini-regular real analytic germ $f \in \mathbb{R}\{x, y\}$ with Newton–Puiseux roots $\phi_1, \dots, \phi_s$, Definition 2.6 defines $\mathcal{V}_a(f)$ as the set of real pair approximations $\phi_{i, j} = \sum_{q < \rho} a_q y^q + g y^\rho$ ($\rho = \mathrm{ord}(\phi_i - \phi_j)$, $g \in \mathbb{R}$ generic) over distinct roots $\phi_i \ne \phi_j$, and states:
  *"Note that $\mathcal{V}_{\mathbb{R}}(f) \subset \mathcal{V}_a(f)$ if $f \in \mathbb{R}\{x, y\}$."*

- **Mathematical issue**:
  While every *non-real* root $\gamma \in \mathrm{Root}(f)$ pairs with its complex conjugate $\overline{\gamma} \in \mathrm{Root}(f)$ at the first non-real exponent $\rho = \mathrm{ord}(\gamma - \overline{\gamma})$, giving $\gamma^{\mathbb{R}} = \gamma_{\text{pair}}(\gamma, \overline{\gamma}) \in \mathcal{V}_a(f)$, each *real* root $\gamma \in \mathrm{Root}_{\mathbb{R}}(f)$ has $\gamma^{\mathbb{R}} = \gamma \in \mathcal{V}_{\mathbb{R}}(f)$. Because every element of $\mathcal{V}_a(f)(g)$ has a generic real parameter $g$ at some pairwise contact exponent $\rho$, a fixed real root $\gamma$ coincides with a pair approximation at parameter $g$ only when $g$ matches $\mathrm{coeff}_\rho(\gamma)$ (and $\mathcal{V}_a(f)$ is empty when $f$ has only one root). For generic $g \in \mathbb{R}$, $\mathcal{V}_{\mathbb{R}}(f)(g) \subseteq \mathcal{V}_a(f)(g)$ fails whenever $f$ has a real Newton–Puiseux root.

- **Explicit counterexample (`Papers.arxiv_2603_15532.errata_realApprox_subset_realPairApprox_counterexample` in `Papers/arxiv-2603.15532/SeparationExamples.lean`)**:
  Take the reduced polynomial $f(x, y) = x(x - y)$ (mini-regular in $x$ of order $2$ with real Newton–Puiseux roots $0$ and $y$). For every parameter $g \in \mathbb{R}$:
  - $\mathcal{V}_{\mathbb{R}}(f)(g) = \{0, y\}$, whereas $\mathcal{V}_a(f)(g) = \{g y\}$;
  - $g \ne 0 \implies 0 \notin \mathcal{V}_a(f)(g)$, and $g \ne 1 \implies y \notin \mathcal{V}_a(f)(g)$;
  - consequently $\neg(\mathcal{V}_{\mathbb{R}}(f)(g) \subseteq \mathcal{V}_a(f)(g))$ holds for every $g \in \mathbb{R}$.

- **Repair formalized**:
  - `realApprox_mem_realPairApproxFinset_of_not_isRealPuiseux` (`Papers/arxiv-2603.15532/PuiseuxApprox.lean`): proves the sharp inclusion $\gamma^{\mathbb{R}} \in \mathcal{V}_a(f)$ for all *non-real* Newton–Puiseux roots $\gamma$ of a conjugate-closed root set.
  - Real roots $\gamma \in \mathrm{Root}_{\mathbb{R}}(f)$ are bounded directly in Section 3 (`arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left` and `arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right` in `SeparationFormula.lean`) without assuming $\mathcal{V}_{\mathbb{R}}(f) \subseteq \mathcal{V}_a(f)$.
