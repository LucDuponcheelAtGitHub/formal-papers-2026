# Submanifolds of Class $C^{1,\alpha}$ and Sets with Positive $\mu$-Reach (`arXiv:2602.12999v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Vincent Borrelli, Jean-Baptiste Follet, and Boris Thibert,
*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach* (`arXiv:2602.12999v1`,
`math.DG`), including all definitions, lemmas, propositions, theorems, corollaries, remarks,
sharpness examples, and refined statement analyses with formal counterexamples.

## Source & Attribution

- **Title**: *Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*
- **Author(s)**: Vincent Borrelli, Jean-Baptiste Follet, Boris Thibert
- **Copyright**: Copyright © 2026 Vincent Borrelli, Jean-Baptiste Follet, Boris Thibert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12999 (`arXiv:2602.12999v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Root entry point: `Papers/arxiv_2602_12999.lean` (`namespace Papers.arxiv_2602_12999`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2602_12999/Defs.lean` | Offsets (`offsetSet`, `offsetBoundary`, `doubleOffset`), smallest enclosing ball center/radius (`minBallCenter`, `minBallRadius`), generalized gradient (`generalizedGrad`), $\mu$-reach (`muReach`), critical function (`criticalFunction`), $C^{1,\alpha}$ maps/diffeomorphisms/submanifolds, $C^1$ submanifolds with boundary, Lipschitz submanifolds, tangent/normal subspaces, geodesic distance, and sharpness curves `sharpCurve`. |
| `Papers/arxiv_2602_12999/DistanceGradient.lean` | Differentiability of `Metric.infDist` off `Metric.medialAxisCore` (Proposition 2.1), norm formula for `generalizedGrad` (Proposition 2.2), reach characterization (Remark 2.1), normal projection lemma (Lemma 3.1), and Jung's theorem semi-angle bound (Theorem 3.2, Lemma 3.3). |
| `Papers/arxiv_2602_12999/C1AlphaAnalysis.lean` | Taylor remainder characterization of $C^{1,\alpha}$ maps (Lemma 4.2, sharp refinements, and counterexamples), $C^{1,\alpha}$ inverse function theorem (Theorem 4.5), and local inverse Hölder constant bound (Lemma 4.6). |
| `Papers/arxiv_2602_12999/C1MuReach.lean` | Positive $\mu$-reach of compact $C^1$ submanifolds without boundary for every $\mu < 1$ (Theorem 1.1), continuity of the critical function at $0$, and boundary counterexample (Remark 3.1). |
| `Papers/arxiv_2602_12999/BallIntersection.lean` | Transversal intersection of a $C^1$ submanifold with small closed Euclidean balls as a compact $C^1$ submanifold with boundary (Lemma 4.8). |
| `Papers/arxiv_2602_12999/LocalGraph.lean` | Uniform local graph representation over $T_q M$ and uniform $\alpha$-Hölder constant bound on $C^{1,\alpha}$ submanifolds (Proposition 4.7). |
| `Papers/arxiv_2602_12999/GeodesicAndBall.lean` | Bi-Lipschitz equivalence between intrinsic geodesic distance and ambient Euclidean norm on compact connected $C^1$ submanifolds with boundary (Lemma 4.3). |
| `Papers/arxiv_2602_12999/GeodesicHolder.lean` | Equality of intrinsic geodesic distances on `interior M` and `M`, and the sharp $\lambda_M^{1+\alpha}$ refinement of Lemma 4.4 (`lem_carac_c1alpha_2`, `lem_carac_c1alpha_2_exists`). |
| `Papers/arxiv_2602_12999/GeodesicHolderCounterexample.lean` | Slit-annulus counterexamples (`counterexample_lem_carac_c1alpha_2`, `counterexample_lem_carac_c1alpha_2_without_interior_eq`) to Lemma 4.4's linear-$\lambda_M$ factor and omitted $U = \mathrm{interior}(\overline{U})$ regularity condition. |
| `Papers/arxiv_2602_12999/OffsetReach.lean` | Positive reach of offset complement closures $\overline{\mathbb{E}^n \setminus M^r}$ and $C^{1,1}$ reach bound on double-offset boundaries $\partial M^{r,t}$ (Corollary 1.2). |
| `Papers/arxiv_2602_12999/C1AlphaSubmanifolds.lean` | Quantitative generalized gradient bound (Proposition 4.9, Theorem 1.3), critical function bound and $\chi'_M(0) = 0$ for $\alpha > 1/3$ (Corollary 4.1), and joint non-vacuity witness on the unit circle (`nonvacuity_unitCircle_c1alpha`). |
| `Papers/arxiv_2602_12999/SharpnessMedial.lean` | Medial axis characterization for $\mathcal{C}_\alpha = \{(t, |t|^{1+\alpha})\}$ (Lemmas 5.3, 5.4, 5.5) and $\alpha = 0$ counterexample to Lemma 5.4. |
| `Papers/arxiv_2602_12999/Sharpness.lean` | Parametrization of $\chi_{\mathcal{C}_\alpha}$ (Lemma 5.6), asymptotic equivalents of $1 - \chi_{\mathcal{C}_\alpha}(d)^2$ and $\chi'_{\mathcal{C}_\alpha}(d)$ for $\alpha \in (0, 1)$ (Proposition 5.1, Corollary 5.2), derivative regime trichotomy at $0$, and $\alpha = 0$ counterexample. |

## Statement Fidelity Table

| Paper Item (`geometryC1_mureach.tex`) | Lean Identifier (`Papers.arxiv_2602_12999.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Theorem 1.1 (`theo: C1_implique_continuite_fonction_crit`, L231) | `theo_c1_implique_continuite_fonction_crit`, `tendsto_criticalFunction_zero`, `continuousWithinAt_criticalFunction_zero` | `C1MuReach.lean` | Proved |
| Corollary 1.2 (`coro:offsetshavepositivereach`, L235) | `coro_offsets_have_positive_reach`, `exists_pos_coro_offsets_have_positive_reach` | `OffsetReach.lean` | Proved |
| Theorem 1.3 (`theo: majoration_fonction_critique`, L249) | `theo_majoration_fonction_critique`, `federerReachEdist_pos_of_isC1AlphaSubmanifold_one` | `C1AlphaSubmanifolds.lean` | Proved |
| Definition 2.1 (Medial axis $\mathscr{M}(K)$, L286) | `Metric.medialAxisCore` (reused from `PaperLib.Geometry.Euclidean.MedialAxis`) | `Defs.lean` | Canonical carrier |
| Definition 2.2 (`def: reach`, L297) | `Metric.medialReachEdist`, `Metric.federerReachEdist` (reused from `PaperLib`) | `Defs.lean` | Canonical carrier |
| Proposition 2.1 (`prop: distance_differentiable`, L324) | `differentiableAt_infDist_iff_mem_unpSet`, `hasFDerivAt_infDist_of_mem_unpSet`, `hasGradientAt_infDist_generalizedGrad_of_mem_unpSet` | `DistanceGradient.lean` | Proved |
| Definition 2.3 (`def: gradient_generalise`, L334) | `minBallCenter`, `minBallRadius`, `generalizedGrad` | `Defs.lean` | Defined |
| Proposition 2.2 (`prop: expression_grad_g_rayon`, L342) | `prop_expression_grad_g_rayon`, `norm_generalizedGrad_sq` | `DistanceGradient.lean` | Proved |
| Remark 2.1 (`rem:reachrecast`, L347) | `norm_generalizedGrad_eq_one_iff`, `norm_generalizedGrad_eq_one_iff_differentiableAt`, `muReach_one_eq_federerReachEdist` | `DistanceGradient.lean` | Proved |
| Definition 2.4 ($\mu$-reach $\mathrm{reach}_\mu(K)$, L358) | `muReach` | `Defs.lean` | Defined |
| Definition 2.5 (Critical function $\chi_K$, L363) | `criticalFunction` | `Defs.lean` | Defined |
| Lemma 3.1 (`lem_normale_distnace_min_variete`, L426) | `lem_normale_distance_min_variete`, `inner_sub_tangent_eq_zero_of_mem_metricProjSet` | `DistanceGradient.lean` | Proved |
| Remark 3.1 ($q \notin \partial M$ necessary, L439) | `remark_boundary_necessary_for_normal` | `C1MuReach.lean` | Proved |
| Theorem 3.2 (`theo: Jung`, L451) | `theo_jung` | `DistanceGradient.lean` | Proved |
| Lemma 3.3 (`lem: consequnce_Jung`, L455) | `lem_consequence_jung`, `lem_consequence_jung_sin` | `DistanceGradient.lean` | Proved |
| Corollary 4.1 (`coro: majoration_fonction_critique`, L549) | `coro_majoration_fonction_critique`, `hasDerivWithinAt_criticalFunction_zero_of_c1alpha` | `C1AlphaSubmanifolds.lean` | Proved |
| Definitions 4.1–4.3 ($\alpha$-Hölder, locally $\alpha$-Hölder, $C^{1,\alpha}$, L568–579) | `IsHolderOnWith`, `IsHolderOn`, `IsLocallyHolderOn`, `IsC1AlphaOn` | `Defs.lean` | Defined |
| Lemma 4.2 (`lem: carac_c_1_alpha`, L582) | `lem_carac_c1alpha_forward`, `lem_carac_c1alpha_backward`, `lem_carac_c1alpha_backward_six`, `lem_carac_c1alpha_univ`, `lem_carac_c1alpha_locally`, `counterexample_lem_carac_c1alpha_const_swap`, `counterexample_lem_carac_c1alpha_global` | `C1AlphaAnalysis.lean` | Refined + counterexamples (see Formalization Notes §1) |
| Lemma 4.3 (`lem: distance_geodesique_norme_R_n`, L634) | `lem_distance_geodesique_norme_rn` | `GeodesicAndBall.lean` | Proved |
| Lemma 4.4 (`lem: carac_c_1_alpha_2`, L673) | `lem_carac_c1alpha_2`, `lem_carac_c1alpha_2_exists`, `counterexample_lem_carac_c1alpha_2`, `counterexample_lem_carac_c1alpha_2_without_interior_eq` | `GeodesicHolder.lean`, `GeodesicHolderCounterexample.lean` | Refined + counterexamples (see Formalization Notes §2) |
| Definition 4.4 ($C^{1,\alpha}$-diffeomorphism, L700) | `IsC1AlphaDiffeoOn` | `Defs.lean` | Defined |
| Theorem 4.5 (`theo: inverse_function`, L707) | `theo_inverse_function_c1alpha` | `C1AlphaAnalysis.lean` | Proved |
| Lemma 4.6 (`lem: constant_holder_inversion_local`, L753) | `lem_constant_holder_inversion_local_sharp`, `lem_constant_holder_inversion_local` | `C1AlphaAnalysis.lean` | Proved |
| Definition 4.5 ($C^{1,\alpha}$ submanifold, L815) | `IsC1AlphaSubmanifold`, `IsC1AlphaSubmanifoldIn` | `Defs.lean` | Defined |
| Proposition 4.7 (`prop: graph_constant_holder_global`, L834) | `prop_graph_constant_holder_global`, `prop_graph_uniform_ball` | `LocalGraph.lean` | Proved |
| Lemma 4.8 (`lem: intersection_variete_boule`, L1030) | `lem_intersection_variete_boule` | `BallIntersection.lean` | Proved |
| Proposition 4.9 (`prop: lien_C_1alpha_grad_g`, L1050) | `prop_lien_c1alpha_grad_g` | `C1AlphaSubmanifolds.lean` | Proved |
| Proposition 5.1 (`prop: equivalent_fct_critique_cas_pair`, L1157) | `prop_equivalent_fct_critique_cas_pair`, `counterexample_prop_equivalent_fct_critique_alpha_zero` | `Sharpness.lean` | Proved for $\alpha \in (0, 1)$ + $\alpha = 0$ counterexample (see Formalization Notes §3) |
| Corollary 5.2 & Remark (`coro: equivalent_derive_fonction_crit_cas_pair`, L1185–1201) | `coro_equivalent_derive_fonction_crit_cas_pair`, `hasDerivWithinAt_criticalFunction_sharpCurve_of_gt`, `hasDerivWithinAt_criticalFunction_sharpCurve_one_third`, `tendsto_slope_criticalFunction_sharpCurve_of_lt` | `Sharpness.lean` | Proved |
| Lemma 5.3 (`lem: medial_axis_moitie_de_courbe`, L1216) | `lem_medial_axis_moitie_de_courbe` | `SharpnessMedial.lean` | Proved |
| Lemma 5.4 (`lem: cas_pair_inegalite_intermediare`, L1282) | `lem_cas_pair_inegalite_intermediare_one`, `lem_cas_pair_inegalite_intermediare_two`, `counterexample_lem_cas_pair_alpha_zero` | `SharpnessMedial.lean` | Proved for $\alpha \in (0, 1)$ + $\alpha = 0$ counterexample (see Formalization Notes §3) |
| Lemma 5.5 (`lem: medial_axis_exemple_fonction_pair`, L1310) | `lem_medial_axis_exemple_fonction_pair` | `SharpnessMedial.lean` | Proved |
| Lemma 5.6 (`lem: fonction_pair_C1alpha`, L1371) | `lem_fonction_pair_c1alpha` | `Sharpness.lean` | Proved |

## Formalization Notes

During formalization of `arXiv:2602.12999v1`, three minor, repairable statement discrepancies were
identified. In each case, a formal counterexample to the literal statement and a sharp refinement
suffering no loss for downstream results have been verified under standard Lean axioms:

### 1. Constants and Domain Hypothesis in Lemma 4.2 (`geometryC1_mureach.tex:582-594`, `arXiv:2602.12999v1`)

- **Observation:**
  1. For $g \in C^1(U, F)$ on a convex open set $U$ and $\alpha \in [0, 1]$, Lemma 4.2 states that (1) $\|\mathrm{d}g_x - \mathrm{d}g_y\|_{\mathcal{L}} \le C \|x - y\|_E^\alpha$
     and (2) $\|g(y) - g(x) - \mathrm{d}g_x(y - x)\|_F \le C' \|y - x\|_E^{1+\alpha}$ are equivalent
     with $(1 + \alpha) C \le C' \le 6 C$. Integrating along $[x, y]$ yields (1) $\Rightarrow$ (2)
     with $C' = \frac{C}{1 + \alpha}$, so the stated lower bound $(1 + \alpha) C \le C'$ is inverted
     whenever $C$ is the sharp Hölder constant and $\alpha > 0$. Conversely, (2) $\Rightarrow$ (1)
     holds with $C = 2(1 + 2^\alpha) C' \le 6 C'$ whenever the open ball $B(x, \|x - y\|)$ lies in
     $U$ (matching the step at `geometryC1_mureach.tex:613`).
  2. Lemma 4.2 also states that (2) $\Rightarrow$ (1) globally on $U$ does not require convexity of
     $U$. Even on a convex open set $U$, a global Taylor bound (2) on $U$ does not imply a global
     $\alpha$-Hölder bound (1) on $U$ without ball containment $B(x, \|x - y\|) \subseteq U$ (such
     as $U = \mathbb{E}^n$ or locally on neighborhoods $V \subseteq U$).
- **Formal counterexamples:**
  - `Papers.arxiv_2602_12999.counterexample_lem_carac_c1alpha_const_swap` (`C1AlphaAnalysis.lean`):
    $g(x) = x^2 / 2$ on $\mathbb{R}$ with $\alpha = 1$, where $C = 1$ is sharp while the optimal
    remainder constant is $C' = 1/2 < 2 = (1 + \alpha) C$.
  - `Papers.arxiv_2602_12999.counterexample_lem_carac_c1alpha_global` (`C1AlphaAnalysis.lean`):
    $U = \mathbb{R} \times (-1, 1) \subset \mathbb{E}^2$, $\alpha = 1/2$, and $g(u, v) = u v$, which
    satisfies (2) globally with $C' = \sqrt{2}$ while
    $\|\mathrm{d}g_{(u_1, 0)} - \mathrm{d}g_{(u_2, 0)}\|_{\mathcal{L}} / |u_1 - u_2|^{1/2} = |u_1 - u_2|^{1/2} \to \infty$.
- **Sharp refinement:** `lem_carac_c1alpha_forward` ($C' = C / (1 + \alpha)$ on convex open $U$),
  `lem_carac_c1alpha_backward` and `lem_carac_c1alpha_backward_six` ($C = 2(1 + 2^\alpha) C' \le 6 C'$
  when $B(x, \|x - y\|) \subseteq U$), `lem_carac_c1alpha_univ` ($U = E$), and
  `lem_carac_c1alpha_locally` (local equivalence on arbitrary open $U$).

### 2. Exponent of $\lambda_M$ and Domain Condition in Lemma 4.4 (`geometryC1_mureach.tex:673-680`, `arXiv:2602.12999v1`)

- **Observation:**
  1. **Exponent of $\lambda_M$:** Lemma 4.4 states the
     remainder bound with linear factor $\frac{C \cdot \lambda_M}{1 + \alpha} \|y - x\|^{1+\alpha}$.
     In the proof (`geometryC1_mureach.tex:693-695`), substituting
     $\mathrm{d}_g(x, y) \le \lambda_M \|x - y\|$ into $\frac{C}{1 + \alpha} \mathrm{d}_g(x, y)^{1+\alpha}$
     produces $\lambda_M^{1+\alpha}$, which is strictly larger than $\lambda_M$ whenever
     $\lambda_M > 1$ and $\alpha > 0$.
  2. **Interior-of-closure domain condition:** Lemma 4.4 assumes only that $U \subset \mathbb{E}^n$
     is a connected open set whose closure $M := \overline{U}$ is a compact connected $C^1$
     submanifold, which does not rule out lower-dimensional slits inside $\mathrm{interior}(M)$
     (so $\mathrm{d}_g^U$ can be arbitrarily larger than $\mathrm{d}_g^M$). Without the domain
     condition $U = \mathrm{interior}(\overline{U})$, the remainder bound fails even with the
     sharpened $\lambda_M^{1+\alpha}$ factor.
- **Formal counterexamples:**
  - `Papers.arxiv_2602_12999.counterexample_lem_carac_c1alpha_2`
    (`GeodesicHolderCounterexample.lean`): a smooth image of a disk forming a thin slit annulus
    $U = \mathrm{interior}(\overline{U}) \subset \mathbb{E}^2$ with $\alpha = 1$, $C = 1$, and
    $f(x, y) = \mathrm{arg}(x + i y)$, where two points $x, y \in U$ across the slit satisfy
    $\|y - x\| \le 6\eta$ ($\eta = 10^{-3}$), $\lambda_M \le 16002$, and
    $\|f(y) - f(x) - \mathrm{d}f_x(y - x)\| > \frac{C \lambda_M}{1 + \alpha} \|y - x\|^2$.
  - `Papers.arxiv_2602_12999.counterexample_lem_carac_c1alpha_2_without_interior_eq`
    (`GeodesicHolderCounterexample.lean`): the zero-width slit annulus
    $U = \{z \in \mathbb{E}^2 : 1 < \|z\| < 2\} \setminus ([-2, -1] \times \{0\})$, where
    $M := \overline{U} = \{1 \le \|z\| \le 2\}$ is a compact connected $C^1$ submanifold with
    boundary, $\mathrm{d}f$ is globally $1$-Lipschitz on $U$ for $f(x, y) = \mathrm{arg}(x + i y)$,
    and yet the conclusion fails across the slit even with the $\lambda_M^{1+\alpha}$ factor.
- **Sharp refinement:** `lem_carac_c1alpha_2` and `lem_carac_c1alpha_2_exists`
  (`GeodesicHolder.lean`) prove the bound under $U = \mathrm{interior}(\overline{U})$ with factor
  $\frac{C \cdot \lambda_M^{1+\alpha}}{1 + \alpha}$, together with `geodesicDist_interior_eq`
  showing that intrinsic geodesic distances on $U = \mathrm{interior}(\overline{U})$ and
  $\overline{U}$ coincide.

### 3. Endpoint $\alpha = 0$ in Proposition 5.1, Corollary 5.2, and Lemma 5.4 (`geometryC1_mureach.tex:1157-1160, 1185-1188, 1282-1288`, `arXiv:2602.12999v1`)

- **Observation:** While Section 5 introduces $\mathcal{C}_\alpha := \{(t, |t|^{1+\alpha}) : t \in \mathbb{R}\}$
  for $\alpha \in (0, 1)$ (`geometryC1_mureach.tex:1156`), the displayed statements of Proposition 5.1,
  Corollary 5.2, and Lemma 5.4 write $\alpha \in [0, 1[$. At $\alpha = 0$,
  $\chi_{\mathcal{C}_0}(d) = 1/\sqrt{2}$ identically for all $d > 0$, giving
  $1 - \chi_{\mathcal{C}_0}(d)^2 = 1/2 \neq 1 = (1 + 0)^{2/(1-0)} d^0$, $\chi'_{\mathcal{C}_0}(d) = 0$,
  and equality in both strict inequalities of Lemma 5.4.
- **Formal counterexamples:** `Papers.arxiv_2602_12999.counterexample_prop_equivalent_fct_critique_alpha_zero`
  (`Sharpness.lean`) and `Papers.arxiv_2602_12999.counterexample_lem_cas_pair_alpha_zero`
  (`SharpnessMedial.lean`).
- **Sharp refinement:** `prop_equivalent_fct_critique_cas_pair`,
  `coro_equivalent_derive_fonction_crit_cas_pair`, `lem_cas_pair_inegalite_intermediare_one`, and
  `lem_cas_pair_inegalite_intermediare_two` are proved for every $\alpha \in (0, 1)$, while Lemmas
  5.3, 5.5, and 5.6 are proved for all $\alpha \in [0, 1)$.

## Non-Vacuity & Figures

- **Non-vacuity:** `Papers.arxiv_2602_12999.nonvacuity_unitCircle_c1alpha`
  (`Papers/arxiv_2602_12999/C1AlphaSubmanifolds.lean`) proves unconditionally that the unit circle
  $S^1 \subset \mathbb{E}^2$ is nonempty, compact, an embedded $C^1$ submanifold without boundary, a
  $C^1$ submanifold with boundary, and a $C^{1,\alpha}$ submanifold for every $\alpha \in [0, 1]$,
  satisfying all standing hypotheses of Theorems 1.1 and 1.3 and Corollaries 1.2 and 4.1.
- **Diagrams and numerical plots:** The geometric constructions illustrated in Figures 1, 3, 4, and 5
  of `geometryC1_mureach.tex` (`def_gradient_generalise_large.png`, `contre_exemple_non_compact.png`,
  `proof-theoremC1.pdf`, and `demo_regularite_C_1_alpha.png`) are faithfully formalized in the
  corresponding definitions and proofs. Figures 2, 6, and 7 (`medial_axis_fonction_x2.png`,
  `fonction_critique_x2.png`, `fonction_exemple_pair.png`, `graphe_x3-2_avec_medial_axis.png`, and
  `comparaison_valeur_alpha.png`) are illustrative plots and numerical simulations of $\chi_{\mathcal{C}_\alpha}$.
