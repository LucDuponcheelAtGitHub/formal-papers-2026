# On the Maximum Product of Distances of Diameter 2 Point Sets (`arXiv:2603.07088`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the maximum product of distances of diameter $2$ point sets*
- **Author(s)**: Stijn Cambie, Arne Decadt, Yanni Dong, Tao Hu, Quanyu Tang
- **Copyright**: Copyright © 2026 Stijn Cambie, Arne Decadt, Yanni Dong, Tao Hu, Quanyu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07088 (`arXiv:2603.07088v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero conjecture axioms (`ConjectureExtrPolygonProperties` is formalized as a `Prop` predicate `Papers.arxiv_2603_07088.ConjectureExtrPolygonProperties`).

Every rigorous theorem, proposition, lemma, claim, analytical identity, and remark in `paper.tex` (`arXiv:2603.07088`) is formalized faithfully under `namespace Papers.arxiv_2603_07088`, subject to the following factual scope notes:

1. **Clause (iii) of `conj:extrpolygonproperties` at $n = 4$**: Clause (iii) as stated in `paper.tex:368` asserts that for every even $n \ge 3$ maximizer, the diameter graph consists of a cycle $C_{n-3}$ with three pendant edges attached. Since $n = 4$ has $n - 3 = 1$ (no simple graph has a $1$-cycle) and the unique maximizer up to congruence is the kite (`Papers.arxiv_2603_07088.isMaximizer_kiteConfig`) whose diameter graph is a $3$-cycle with one pendant edge, `Papers.arxiv_2603_07088.ConjectureExtrPolygonProperties` scopes clause (iii) to $n \ge 6$ and `Papers.arxiv_2603_07088.kiteConfig_counterexample_conj_iii` records the $n = 4$ counterexample; see [Formalization Notes](#formalization-notes).
2. **`EReal` lower-bound formulation**: Because an unconditional upper bound on $\overline{\Delta}_{\max}(n)$ remains open (`paper.tex:373`), the $\liminf$ lower bounds in Theorems `thr:6mult` and `thm:main_unifom_even_n_1` (`liminf_normalizedDeltaMax_ge`, `liminf_even_normalizedDeltaMax_ge`) are stated in `EReal` (`Filter.liminf (fun n ↦ (normalizedDeltaMax n : EReal)) Filter.atTop`).
3. **Numerical/computer-assisted sections in Section 3**: The computer-assisted graph enumerations, gradient-descent/IPopt numerical searches, Maple degree-$26$ derivative calculations, and numerical values in Section 3.1 ($n = 6$ heuristic global optimality claim), Section 3.2 ($n \in \{8, 10\}$), Section 3.3 (numerical roots $\alpha \approx 0.26175825$ for $n = 12$), and Table 1 (`tab:lowerboundsDelta`, even $4 \le n \le 68$) are heuristic/numerical computations in the source paper rather than formal proofs. The rigorous analytical constructions, lower bounds, and exact algebraic identities from those subsections—namely the $n = 6$ explicit kite-extension lower bound `hexagonSixConfig_le_normalizedDeltaMax`, the general $D_3$-orbit factorization `discProd_dihedralOrbital` (`eq:DeltaDihedral`), and the $n = 12$ equations `dodecagon_cos_alpha_ge`, `dodecagon_z1_eq` (`eq:z1-of-alpha`), `dodecagon_z2_cubed_im_nonpos`, and `dodecagon_discProd_sixth_root`—are all formalized in full.

## Module Architecture

### Reusable Library Module (`PaperLib`)

- [`PaperLib/Geometry/Polygon/ReinhardtPerimeter.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Polygon/ReinhardtPerimeter.lean): Cauchy width-projection perimeter integral (`Polygon.four_mul_perimeter_eq_integral_abs_inner`), global extremality of local linear extrema (`Polygon.IsWeaklyPosConvex.le_of_localMin_at`), the Reinhardt (1922) / Datta (1997) sharp perimeter-diameter inequality for convex polygons (`Polygon.IsStrictlyPosConvex.perimeter_le_two_mul_natCast_mul_diam_mul_sin_complex`), and sharpness on regular odd polygons.

### Paper Formalization (`Papers/arxiv_2603_07088/`)

- [`Papers/arxiv_2603_07088.lean`](Papers/arxiv_2603_07088/): top-level umbrella re-exporting all 20 paper modules.
- [`Defs.lean`](Papers/arxiv_2603_07088/Defs.lean): distance product `discProd`, normalized discriminant `normalizedDiscProd`, feasibility `IsDiamTwoFeasible`, `deltaMax`, `normalizedDeltaMax`, `IsMaximizer`, attainment `exists_isMaximizer`, `rootsOfUnity` and `discProd_rootsOfUnity` (`lem:rootsV`), `regularOddDiamTwo` and `tendsto_inv_cos_pi_div_two_mul_pow`, `diameterGraph`, `IsOddCycleWithPendants` + `.isUnicyclic`, congruence `IsCongruent`, `nlpActiveSet`, and `ConjectureExtrPolygonProperties` (`conj:extrpolygonproperties`).
- [`DiameterGraph.lean`](Papers/arxiv_2603_07088/DiameterGraph.lean): Hopf–Pannwitz edge bound (`lem:hopf_Pannwitz1`), minimum degree $\ge 1$ (`lem:degge1`), extreme points (`prop:extreme_point_of_conv_1`), connectivity (`lem:conn`), intersecting diameters (`lem:DiametersIntersect`), absence of even cycles (`lem:NoC4`), and Woodall's classification (`thm:Woodall`, `thr:structure_diametergraph`).
- [`KKT.lean`](Papers/arxiv_2603_07088/KKT.lean): nonlinear program `nlpProgram` (`NLPKKT`), global Mangasarian–Fromovitz constraint qualification `hasMFCQ_nlpProgram`, injectivity of local maximizers, and first-order KKT conditions (`thm:KKTNec`, `eq:summationth12`).
- [`SmallNConfigs.lean`](Papers/arxiv_2603_07088/SmallNConfigs.lean): exact values for $0 \le n \le 3$ (unlabelled Proposition), square benchmark and non-optimality (`not_isMaximizer_squareConfig`), `kiteConfig`, `p4SaddleConfig`, and KKT system resolution `solve_p4_kkt_equations` (`claim:solve_equations_vv1`).
- [`SmallNFour.lean`](Papers/arxiv_2603_07088/SmallNFour.lean): uniqueness of `kiteConfig` and $\overline{\Delta}_{\max}(4) = 16(7 - 4\sqrt{3})$ (`prop:n4`, `app:proof_n4`), diameter graph structure of `kiteConfig`, and `kiteConfig_counterexample_conj_iii`.
- [`SmallNFive.lean`](Papers/arxiv_2603_07088/SmallNFive.lean): cyclic convex ordering of maximizers, bridge to `ReinhardtPerimeter`, and regular pentagon uniqueness and exact value `normalizedDeltaMax_five` (`prop:n5`).
- [`SmallNSixAndTwelve.lean`](Papers/arxiv_2603_07088/SmallNSixAndTwelve.lean): explicit $n = 6$ configuration `hexagonSixConfig` and lower bound, general $6m$-point $D_3$-orbit factorization `discProd_dihedralOrbital` (`eq:DeltaDihedral`), and $n = 12$ parametrization (`eq:z1-of-alpha`) and sixth-root discriminant formula.
- [`SixMultPolygon.lean`](Papers/arxiv_2603_07088/SixMultPolygon.lean): $6k$-gon constructions `sixMultX`, `sixMultY`, `sixMultPoly`, $\Delta(X)$, $2k$-shift invariance, and same-block distance equality.
- [`SixMultDiameter.lean`](Papers/arxiv_2603_07088/SixMultDiameter.lean): edge-direction bijection (`clm:directions`), `diam_sixMultY_eq` (`lem:diamY`, `app:diamY`), diameter-$2$ feasibility of $P$, and $\overline{\Delta}(P)$ formula.
- [`SixMultRegimes.lean`](Papers/arxiv_2603_07088/SixMultRegimes.lean): exact complex telescoping and squared-distance identities for Regimes 1–3.
- [`SixMultFactorization.lean`](Papers/arxiv_2603_07088/SixMultFactorization.lean): block factorization `discProd_sixMult_Y_div_X` into Regime 1–3 products and boundary factor `sixMultRegime2BdyProd`.
- [`SixMultIntegrals.lean`](Papers/arxiv_2603_07088/SixMultIntegrals.lean): continuum integrands `sixMultH1`–`sixMultH3`, constants `sixMultC1`–`sixMultC3`, `sixMultLimit` ($C_*$), and exact closed-form double integrals (Appendix C, `app:AnIntegral`).
- [`SixMultRiemann.lean`](Papers/arxiv_2603_07088/SixMultRiemann.lean): fourth-order trigonometric and log Taylor remainder estimates and 2D Riemann-sum convergence over modular subgrids `modGrid` / `modGridLt`.
- [`SixMultRegimeLimits.lean`](Papers/arxiv_2603_07088/SixMultRegimeLimits.lean): Regime 1–3 asymptotic limits on full and step-$s$ modular subgrids (`lem:2ndregime`, `lem:3rdregime`, `lem:4thregime`).
- [`SixMultAsymptotics.lean`](Papers/arxiv_2603_07088/SixMultAsymptotics.lean): $6 \mid n$ limit $C_*$, subsampled $2k$-gon `sixMultPolySub` limit $C_*^{1/9}$, and full Theorem `thr:6mult` (`thr_6mult`, `liminf_normalizedDeltaMax_ge`).
- [`PerturbedPolygon.lean`](Papers/arxiv_2603_07088/PerturbedPolygon.lean): triangular wave `tri`, `circDist`, `gPerturb` (`lem:gprops`), `pertConfig` and diameter-$2$ bound (`lem:diameter`), `pertRho` (`lem:rhoBound`), `lem:taylor`, `lem:linearCancel`, `lem:logAsym`, `JConst`, and Riemann convergence `lem:Riemann`.
- [`PerturbedOddFreq.lean`](Papers/arxiv_2603_07088/PerturbedOddFreq.lean): diameter-$2$ feasibility for arbitrary odd frequencies `pertConfigFreq` (Remark: Other odd frequencies).
- [`FourierKernel.lean`](Papers/arxiv_2603_07088/FourierKernel.lean): cosine Fourier series of `tri` (`lem:triFourier`), Fourier coefficients `fPerturbCoeff`, and orthogonality integral `integral_rkKernel_mul_rkKernel` (`lem:RkIntegral`).
- [`FourierFejer.lean`](Papers/arxiv_2603_07088/FourierFejer.lean): Fejér means `fejerMean`, uniform circle-Lipschitz preservation (`lem:FejerLip`), and uniform convergence.
- [`FourierEvaluation.lean`](Papers/arxiv_2603_07088/FourierEvaluation.lean): Parseval-type evaluation `bQuad_eq_tsum` (`lem:JFourier`), closed form `JConst_eq` and `JConst_neg` (`lem:Jvalue`), and Theorem `thm:main_unifom_even_n_1` (`tendsto_normalizedDiscProd_pertConfig`, `exp_seven_div_twentyFour_zeta3_sub_gt_one`, `liminf_even_normalizedDeltaMax_ge`).

## Paper-to-Lean Correspondence

| Paper label (`paper.tex`) | Lean declaration(s) (`Papers.arxiv_2603_07088.*`) |
| :--- | :--- |
| Footnote 1 (attainment) | `exists_isMaximizer` |
| `\label{thr:structure_diametergraph}` | `diameterGraph_isUnicyclic_or_isCaterpillar` |
| `\label{thr:6mult}` | `thr_6mult`, `exists_sixMult_tendsto`, `tendsto_normalizedDiscProd_sixMultPoly`, `tendsto_normalizedDiscProd_sixMultPolySub`, `liminf_normalizedDeltaMax_ge`, `one_lt_sixMultLimit_rpow_ninth` |
| `\label{thm:main_unifom_even_n_1}` | `tendsto_normalizedDiscProd_pertConfig`, `exp_seven_div_twentyFour_zeta3_sub_gt_one`, `liminf_even_normalizedDeltaMax_ge` |
| `\label{conj:extrpolygonproperties}` | `ConjectureExtrPolygonProperties` (clause (iii) scoped to `6 ≤ n`; see [Formalization Notes](#formalization-notes)) |
| `\label{lem:hopf_Pannwitz1}` | `hopf_pannwitz_edge_bound`, `hopf_pannwitz_middle_neighbor_degree_one`, `hopf_pannwitz_no_three_nontrivial_neighbors` |
| `\label{lem:degge1}` | `exists_diam_pair_of_isMaximizer`, `degree_pos_of_isMaximizer` |
| `\label{prop:extreme_point_of_conv_1}` | `mem_extremePoints_convexHull_of_isMaximizer`, `no_three_collinear_of_isMaximizer` |
| `\label{lem:conn}` | `diameterGraph_connected_of_isMaximizer` |
| `\label{lem:DiametersIntersect}` | `diameter_segments_intersect` |
| `\label{thm:Woodall}` | `diameterGraph_isCaterpillar_or_isOddCycleWithPendants` |
| `\label{lem:NoC4}` | `diameterGraph_no_even_cycle` |
| `\label{NLPKKT}`, `\label{eq:summationth12}` | `nlpProgram`, `hasMFCQ_nlpProgram`, `exists_kkt_multipliers_of_isLocalMaxOn_discProd`, `exists_kkt_multipliers_of_isMaximizer` |
| Section 3.1 unlabelled Prop ($n \le 3$) | `normalizedDeltaMax_zero`, `normalizedDeltaMax_one`, `normalizedDeltaMax_two`, `normalizedDeltaMax_three` |
| Section 3.1 square benchmark (`n = 4`) | `squareConfig`, `isDiamTwoFeasible_squareConfig`, `normalizedDiscProd_squareConfig`, `not_isMaximizer_squareConfig` |
| `\label{prop:n4}`, `\label{claim:solve_equations_vv1}` | `normalizedDeltaMax_four`, `isMaximizer_kiteConfig`, `isCongruent_kiteConfig_of_isMaximizer`, `solve_p4_kkt_equations` |
| `\label{prop:n5}` | `normalizedDeltaMax_five`, `isMaximizer_regularOddDiamTwo_five`, `isCongruent_regularOddDiamTwo_five_of_isMaximizer` |
| Section 3.1 ($n = 6$), Section 3.3 | `hexagonSixConfig_le_normalizedDeltaMax`, `hexagonSix_formula_eq`, `discProd_dihedralOrbital`, `dodecagon_cos_alpha_ge`, `dodecagon_z1_eq`, `dodecagon_z2_cubed_im_nonpos`, `dodecagon_discProd_sixth_root` |
| `\label{clm:directions}`, `\label{app:diamY}` | `sixMultDirIdx_mod_bijective`, `diam_sixMultY_eq`, `isDiamTwoFeasible_sixMultPoly` |
| `\label{lem:2ndregime}`–`\label{lem:4thregime}`, `\label{app:AnIntegral}` | `integral_sixMultH1`, `integral_sixMultH2`, `integral_sixMultH3`, `tendsto_sixMultRegime1Prod`, `tendsto_sixMultRegime2Prod`, `tendsto_sixMultRegime2BdyProd`, `tendsto_sixMultRegime3Prod_sq` |
| `\label{lem:gprops}`, `\label{lem:diameter}` | `abs_tri_le_one`, `gPerturb_add_pi`, `abs_gPerturb_sub_le`, `isDiamTwoFeasible_pertConfig`, `pertConfig_antipodal_norm_sub` |
| `\label{lem:rootsV}` | `discProd_rootsOfUnity` |
| `\label{lem:rhoBound}`, `\label{lem:logAsym}` | `norm_pertRho_le`, `abs_log_norm_one_add_sub_le`, `sum_pertRho_eq_zero`, `tendsto_log_normalizedDiscProd_add_quad` |
| `\label{lem:Riemann}` | `tendsto_quad_sum_pertRho` |
| Remark (*Other odd frequencies*) | `isDiamTwoFeasible_pertConfigFreq_of_le`, `exists_pertAmp_isDiamTwoFeasible_pertConfigFreq` |
| `\label{lem:triFourier}`, `\label{lem:FejerLip}` | `hasSum_tri_fourier`, `integral_rkKernel_mul_rkKernel`, `lipschitz_fejerMean`, `tendstoUniformly_fejerMean` |
| `\label{lem:JFourier}`, `\label{lem:Jvalue}` | `bQuad_eq_tsum`, `JConst_eq_tsum`, `JConst_eq`, `JConst_neg` |

## Formalization Notes

1. **Conjecture `\ref{conj:extrpolygonproperties}`, clause (iii) — $n = 4$ edge case (`paper.tex:368`, `arXiv:2603.07088`)**
   - **Statement in source**: Under the standing assumption `Fix n ≥ 3`, clause (iii) states: *"If $n$ is even, the diameter graph of $P$ is obtained from a cycle $C_{n-3}$ by attaching three pendant edges to vertices of the cycle."*
   - **Statement discrepancy**: For the smallest even order $n = 4$ (which satisfies $n \ge 3$), $n - 3 = 1$, and a simple graph cannot contain a cycle of length $1$. By Proposition `\ref{prop:n4}`, every $4$-point maximizer is congruent to the kite `kiteConfig` (`Papers.arxiv_2603_07088.isMaximizer_kiteConfig`, `Papers.arxiv_2603_07088.isCongruent_kiteConfig_of_isMaximizer`), whose diameter graph is a $3$-cycle $C_3$ with one pendant edge attached (`Papers.arxiv_2603_07088.isOddCycleWithPendants_diameterGraph_kiteConfig`, `Papers.arxiv_2603_07088.isUnicyclic_diameterGraph_kiteConfig`).
   - **Formal verification & repair**: Proved under standard Lean axioms in `Papers/arxiv_2603_07088/SmallNFour.lean` via `Papers.arxiv_2603_07088.kiteConfig_counterexample_conj_iii` (together with `isMaximizer_kiteConfig` and `isOddCycleWithPendants_diameterGraph_kiteConfig`). In `Papers.arxiv_2603_07088.ConjectureExtrPolygonProperties` (`Papers/arxiv_2603_07088/Defs.lean`), clause (iii) is scoped to $n \ge 6$ (`6 ≤ n`), matching the regime $n - 3 \ge 3$ where a cycle $C_{n-3}$ exists.
