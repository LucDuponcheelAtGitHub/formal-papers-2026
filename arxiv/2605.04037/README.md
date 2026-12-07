# Lean 4 Formalization of `arXiv:2605.04037v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies and formalization notes encountered while translating Giulia Sambataro and Virginie Ehrlacher, *"Model order reduction for parametrized variational inequalities: application to crowd motion"* (`arXiv:2605.04037v1`, https://arxiv.org/abs/2605.04037, licensed under CC BY 4.0; see `## Source & Attribution` for full attribution), into Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Threshold Regime for the Second Greedy Parameter in Appendix A.1 (`paper.tex:1169-1216`)

### Source Statement

In Appendix A, Subsection A.1 (*"Greedy algorithm"*, Proposition 1 at `paper.tex:1169-1176`, proof at `paper.tex:1178-1216`), for parameter domain $[\underline{a}, \overline{a}] \times [\underline{p}, \overline{p}]$ with $0 < \underline{a} < \overline{a}$ and $0 < \underline{p} < \overline{p}$ and first selected greedy mode $\psi_1 = \lambda_{\overline{a}, \overline{p}} = \overline{p} \varphi_{\overline{a}}$, the reduced-cone projection residual after step 1 is shown to factor as

$$\mathcal{F}(a, p) = \min_{k \ge 0} \lVert p \varphi_a - k \overline{p} \varphi_{\overline{a}} \rVert_{L^2(\mathbb{R})}^2 = p^2 G(a), \qquad G(a) := \frac{4}{3} a - \frac{3}{4 \overline{a}} J(a, \overline{a})^2,$$

where $J(a, \overline{a}) = \langle \varphi_a, \varphi_{\overline{a}} \rangle_{L^2(\mathbb{R})}$. At `paper.tex:1203-1215`, the proof differentiates $G(a)$ and concludes that $G'(a) < 0$ on $(\underline{a}, \overline{a})$, asserting that $G(a)$ is strictly decreasing on $[\underline{a}, \overline{a}]$ for all $0 < \underline{a} < \overline{a}$ and hence that the second selected greedy parameter is unconditionally $\sigma_2^\star = (\underline{a}, \overline{p})$.

### Analysis and Regime Boundary

The factorization $\mathcal{F}(a, p) = p^2 G(a)$ and the optimal cone coefficient $k^\star(a, p) = \frac{3 p}{4 \overline{p} \overline{a}} J(a, \overline{a})$ hold unconditionally for all $a \in (0, \overline{a}]$ and $p, \overline{p} > 0$. However, $G(a)$ vanishes at both endpoints of $[0, \overline{a}]$ ($\lim_{a \downarrow 0} G(a) = 0$ and $G(\overline{a}) = 0$) and is strictly positive on $(0, \overline{a})$. By scale invariance,

$$G(a) = \overline{a} \, G_1\!\left(\frac{a}{\overline{a}}\right), \qquad G_1(\rho) := \frac{4}{3} \rho - \frac{3}{4} J_1(\rho)^2, \qquad J_1(\rho) := J(\rho, 1) \quad (\rho \in (0, 1]).$$

Differentiating gives $G_1'(\rho) = \frac{4}{3} - \frac{3}{2} J_1(\rho) J_1'(\rho)$. As $\rho \downarrow 0$, $J_1(\rho) = \frac{\pi}{2} \rho + O(\rho^3)$ and $J_1'(\rho) \to \frac{\pi}{2}$, so

$$\lim_{\rho \downarrow 0} G_1'(\rho) = \frac{4}{3} > 0, \qquad \lim_{\rho \uparrow 1} G_1'(\rho) = \frac{4}{3} - \frac{3}{2} \cdot \frac{4}{3} \cdot \frac{2}{3} = 0.$$

Moreover, writing $J_1(\rho) = 2 \rho \int_0^{\pi/2} \cos^2 \theta \sqrt{1 - \rho^2 \sin^2 \theta}\,d\theta$ shows that $\rho \mapsto J_1(\rho) J_1'(\rho)$ is strictly concave on $[0, 1]$ (its second derivative is strictly negative on $(0, 1)$). Because $J_1(0^+) J_1'(0^+) = 0 < \frac{8}{9} = J_1(1) J_1'(1^-)$, the product $J_1(\rho) J_1'(\rho)$ crosses the level $\frac{8}{9}$ at a unique critical ratio

$$\rho^\star \in \left(\frac{19}{50}, \frac{2}{5}\right) \qquad (\rho^\star \approx 0.39047).$$

Consequently:
- $G_1$ is strictly increasing on $(0, \rho^\star]$ and strictly decreasing on $[\rho^\star, 1]$.
- On $[\underline{a}, \overline{a}] \times [\underline{p}, \overline{p}]$, the unique global maximizer of $\mathcal{F}(a, p)$ is $(\max(\underline{a}, \rho^\star \overline{a}), \overline{p})$.
- In particular, $(\underline{a}, \overline{p})$ is a global maximizer of $\mathcal{F}$ on $[\underline{a}, \overline{a}] \times [\underline{p}, \overline{p}]$ **if and only if** $\underline{a} \ge \rho^\star \overline{a}$. For instance, on the illustrative interval $[\underline{a}, \overline{a}] = [\frac{3}{10}, 1]$ (`paper.tex:1696`) with $[\underline{p}, \overline{p}] = [\frac{1}{2}, 1]$, one has $\mathcal{F}(\frac{2}{5}, 1) > \mathcal{F}(\frac{3}{10}, 1)$.

### Formalization in Lean 4 and Zero Downstream Impact

In `Papers/arxiv_2605_04037/HertzGreedyStep2.lean`, we formalize:
1. The exact residual formula $\mathcal{F}(a, p) = p^2 G(a)$ and optimal cone projection scalar (`Papers.arxiv_2605_04037.hertzStep2ResidualF_eq_cone_min`), the positivity of the two-mode residual for interior parameters (`Papers.arxiv_2605_04037.hertz_two_mode_residual_pos`), and the modified cone projected greedy (mCPG) Remark (`paper.tex:1218-1227`, `Papers.arxiv_2605_04037.hertz_mCPG_step2_unique_coeff_zero`).
2. The unique critical ratio $\rho^\star$ (`Papers.arxiv_2605_04037.hertzGreedyCriticalRatio`) together with the enclosure $\frac{19}{50} < \rho^\star < \frac{2}{5}$ (`Papers.arxiv_2605_04037.hertzGreedyCriticalRatio_bounds`).
3. A counterexample theorem showing that $(\underline{a}, \overline{p})$ does not maximize $\mathcal{F}$ when $\underline{a} = \frac{3}{10}, \overline{a} = 1, \underline{p} = \frac{1}{2}, \overline{p} = 1$ (`Papers.arxiv_2605_04037.not_hertzGreedyStep2_always_lower_endpoint`).
4. The sharp global maximization theorem (`Papers.arxiv_2605_04037.hertzGreedyStep2_unique_maximizer`) proving that $(\max(\underline{a}, \rho^\star \overline{a}), \overline{p})$ is the unique global maximizer for all $0 < \underline{a} < \overline{a}$ and $0 \le \underline{p} \le \overline{p}$ with $\overline{p} > 0$, together with the necessary and sufficient boundary condition $\underline{a} \ge \rho^\star \overline{a}$ (`Papers.arxiv_2605_04037.hertzGreedyStep2_lower_endpoint_iff`).

**Downstream impact**: None. Subsection A.2 (*"Identification of the parameter from the reduced cone representation"*, `paper.tex:1242-1686`) explicitly fixes the two endpoint basis functions $\psi_1 = \overline{p} \varphi_{\overline{a}}$ and $\psi_2 = \overline{p} \varphi_{\underline{a}}$ for arbitrary $0 < \underline{a} < \overline{a}$ and $\overline{p} > 0$ (which agrees with the greedy pair whenever $\underline{a} \ge \rho^\star \overline{a}$, and also matches the mCPG two-endpoint cone). Every proposition, lemma, theorem, and corollary in Subsection A.2 (Proposition 2, Lemma 1, Proposition 3, Lemma 2, Lemma 3, Theorem A.1, Corollary 1, and Theorem A.2) holds unconditionally as stated for all $0 < \underline{a} < \overline{a}$ and $\overline{p} > 0$, and is proved in full generality.

### 2. Contact Count Arithmetic Evaluation in Section 4 (`paper.tex:761`)

At `paper.tex:761`, for $N^{\mathrm{a}} = 20$ agents and $N^{\mathrm{obst}} = 2$ obstacles, the prose writes $\mathcal{R} = N^{\mathrm{cont}} = \frac{N^{\mathrm{a}}(N^{\mathrm{a}} - 1)}{2} + N^{\mathrm{a}} N^{\mathrm{obst}} = 210$. Evaluating the general formula gives $\frac{20 \cdot 19}{2} + 20 \cdot 2 = 190 + 40 = 230$ (whereas $210$ corresponds to $N^{\mathrm{obst}} = 1$). Both the general formula `Papers.arxiv_2605_04037.card_contactIdx` and the evaluated instance `Papers.arxiv_2605_04037.card_contactIdx_twenty_two` ($= 230$) are proved in `Papers/arxiv_2605_04037/CrowdContactModel.lean`.

## Source & Attribution

- **Title**: *Model order reduction for parametrized variational inequalities: application to crowd motion*
- **Author(s)**: Giulia Sambataro, Virginie Ehrlacher
- **Copyright**: Copyright © 2026 Giulia Sambataro, Virginie Ehrlacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04037 (`arXiv:2605.04037`, `arXiv:2605.04037v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory provides a Lean 4 formalization of `arXiv:2605.04037v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero non-standard axioms and zero unproved placeholders:

1. **Section 2 (`CrowdContactModel.lean`)**: High-fidelity rigid-disk crowd contact geometry in $\mathbb{R}^2$, feasible non-overlapping configuration set, tangent velocity cone, time-discretized Discrete Contact Problem (DCP), equivalence between primal least-squares velocity projection, the first-order variational inequality, and the Karush–Kuhn–Tucker saddle-point system, existence and uniqueness of the primal velocity solution, and full sequence convergence of the Uzawa / Projected Gradient Descent algorithm whenever $0 < \rho < 2 / \lVert \mathbf{B} \rVert_2^2$.
2. **Section 3 (`ReducedOrderModel.lean`)**: Primal POD reduced space and relative projection error, dual reduced polyhedral cone $\hat{\mathcal{W}}_R^+$, Modified Cone Projected Greedy (Algorithm 1), Greedy Index Selection (Algorithm 2), reduced Galerkin least-squares / KKT equivalence under orthonormal primal bases, reduced Uzawa convergence, high-fidelity cone inf-sup constant vanishing in the presence of non-zero non-negative kernel vectors of $\mathbf{B}^T$, Projected Gradient Algorithm (PGA) supremizer enrichment, Empirical Interpolation Method (EIM) exactness, offline/online Empirical Quadrature (Algorithms 3 and 4), and machine-learning-corrected ROM velocity reconstruction.
3. **Appendix A (`HertzElliptic.lean`, `HertzGreedyStep2.lean`, `HertzStochasticOrder.lean`, `HertzIdentification.lean`)**: Complete theoretical study of the dual greedy algorithm and parameter identifiability for the parametrized Hertz contact pressure family $\lambda_{a,p}(r) = p \sqrt{1 - r^2/a^2}\,\mathbf{1}_{[-a, a]}(r)$ in $L^2(\mathbb{R})$, including the complete elliptic integral closed form of $J(u,v) = \langle \varphi_u, \varphi_v \rangle_{L^2(\mathbb{R})}$, Gram matrix positive definiteness, Step-1 and Step-2 greedy residual maximization, radial derivative kernel and integral differentiation formulas, single-crossing overlap probability densities and likelihood-ratio stochastic dominance, strict monotonicity and boundary limits ($0$ and $+\infty$) of the projection-coefficient ratio $R(a) = \lambda_1(a,p)/\lambda_2(a,p)$, and unique bijective parameter identifiability of $(a, p) \in [\underline{a}, \overline{a}] \times (0, \infty)$ from $(\lambda_1(a,p), \lambda_2(a,p))$.
4. **Section 4 (Numerical results, `paper.tex:674-949`)**: Consists of numerical experiments (`SCoPI` simulations, Python `cvxopt`/`scipy` benchmarks, and Random Forest / MLP regression Pareto plots) without additional mathematical theorem statements beyond the formulations formalized in Sections 2 and 3.
5. **Statement Discrepancies (`## Formalization Notes`)**: In Appendix A.1 (Proposition 1, `paper.tex:1169-1176`), the lower-endpoint parameter $(\underline{a}, \overline{p})$ maximizes the Step-2 residual $\mathcal{F}(a, p)$ on $[\underline{a}, \overline{a}] \times [\underline{p}, \overline{p}]$ if and only if $\underline{a} \ge \rho^\star \overline{a}$, where $\rho^\star \in (\frac{19}{50}, \frac{2}{5})$ ($\rho^\star \approx 0.39047$); in general the unique global maximizer is $(\max(\underline{a}, \rho^\star \overline{a}), \overline{p})$. All downstream results in Subsection A.2 hold unconditionally for every $0 < \underline{a} < \overline{a}$ and $\overline{p} > 0$. See `## Formalization Notes` for details (along with a minor arithmetic evaluation note at `paper.tex:761`).

---

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_04037.lean` | Umbrella module re-exporting all six leaf modules |
| `Papers/arxiv_2605_04037/CrowdContactModel.lean` | Section 2 rigid-disk geometry, DCP variational inequality / KKT theory, and Uzawa convergence |
| `Papers/arxiv_2605_04037/ReducedOrderModel.lean` | Section 3 POD, dual reduced cone (Algorithms 1 and 2), Galerkin ROM, cone inf-sup & PGA, EIM, EQ (Algorithms 3 and 4), ML-ROM |
| `Papers/arxiv_2605_04037/HertzElliptic.lean` | Appendix A Hertz profiles in $L^2(\mathbb{R})$, Step 1, Proposition 2 ($K, E$), and Lemma 1 |
| `Papers/arxiv_2605_04037/HertzGreedyStep2.lean` | Appendix A.1 Proposition 1 Step 2 cone residual, mCPG Remark, critical ratio $\rho^\star$, counterexample & sharp maximizer |
| `Papers/arxiv_2605_04037/HertzStochasticOrder.lean` | Appendix A.2 Lemma 2 ($\eta_a, \mathcal{X}', \mathcal{Y}'$) and Lemma 3 ($p_a, q_a$) |
| `Papers/arxiv_2605_04037/HertzIdentification.lean` | Appendix A.2 Proposition 3, Theorem A.1, Corollary 1, and Theorem A.2 |

---

## Source-to-Lean Declaration Map

### Section 2: High-Fidelity Crowd Motion Model (`CrowdContactModel.lean`)

| Source Reference (`paper.tex`) | Mathematical Statement / Object | Lean 4 Declaration (`Papers.arxiv_2605_04037.*`) |
|:--- |:--- |:--- |
| Section 2 (`L172-215`) | Contact index set & cardinality $N^{\mathrm{cont}} = \binom{N^{\mathrm{a}}}{2} + N^{\mathrm{a}} N^{\mathrm{obst}}$ | `ContactIdx`, `card_contactIdx`, `card_contactIdx_twenty_two` |
| Eq. (1) (`L174-183`) | Signed inter-agent / obstacle distances & feasible configuration set $\mathcal{Q}$ | `CrowdGeometry`, `agentPairDist`, `agentObstacleDist`, `feasibleConfigSet`, `agentPairDist_nonneg_iff_disjoint_ball` |
| Eq. (2)–(3) (`L193-213`) | Continuous velocity cone $\mathcal{C}_{\mathbf{q}}$ | `velocityCone` |
| Eq. (4a)–(4d) (`L230-262`) | Time-discretized velocity polyhedron $\mathcal{C}_{\mathbf{q}}^h$, matrix $\mathbf{B}_{\mathbf{q}}$, Euler update | `discrVelocitySet`, `contactMatrix`, `contactDistVec`, `eulerPosUpdate` |
| Eq. (5)–(6) (`L263-285`) | DCP primal projection, variational inequality, & KKT saddle-point equivalence + uniqueness | `IsDCPPrimalSol`, `IsDCPKKTSol`, `isDCPPrimalSol_iff_variationalInequality`, `isDCPPrimalSol_iff_exists_isDCPKKTSol`, `existsUnique_isDCPPrimalSol`, `exists_isDCPKKTSol`, `exists_active_dcp_witness_fin2` |
| Eq. (7a)–(7c) (`L288-301`) | Uzawa / PGD iteration & convergence for $0 < \rho < 2 / \lVert \mathbf{B} \rVert_2^2$ | `uzawaDualStep`, `uzawaDualSeq`, `uzawaPrimalSeq`, `uzawaDualStep_eq_self_iff_isDCPKKTSol`, `uzawa_converges_of_step_lt` |

### Section 3: Linear Reduced Order Model, Hyper-Reduction & ML Correction (`ReducedOrderModel.lean`)

| Source Reference (`paper.tex`) | Mathematical Statement / Object | Lean 4 Declaration (`Papers.arxiv_2605_04037.*`) |
|:--- |:--- |:--- |
| Section 3.1.1 (`L340-388`) | Primal POD space $\hat{\mathcal{V}}_N$ & relative POD residual energy | `primalReducedSubspace`, `podRelativeError`, `podRelativeError_sq_mul_total_eq_podResidualEnergy` |
| Section 3.1.2 (`L390-405`) | Dual reduced cone $\hat{\mathcal{W}}_R^+$ & non-negativity preservation | `dualReducedCone`, `nonneg_of_mem_dualReducedCone` |
| Algorithm 1 (`L407-436`) | Modified Cone Projected Greedy feasible coefficients & normalized non-negative modes | `IsMCPGFeasibleCoeff`, `zero_isMCPGFeasibleCoeff`, `mCPGBasisVec`, `mCPGBasisVec_nonneg_and_norm_one` |
| Algorithm 2 (`L442-462`) | Greedy Index Selection coordinate projection, Pythagorean error, & single-step optimality | `gISProjection`, `gISProjection_eq_sum_single`, `euclidNormSq_sub_gISProjection`, `gISProjection_greedy_step_minimal`, `gISProjection_eq_self_of_support_subset` |
| Eq. (9)–(12) (`L464-510`) | Reduced Galerkin least-squares / KKT equivalence & reduced Uzawa convergence | `reducedSpontVel`, `reducedContactMatrix`, `reducedDistVec`, `reduced_galerkin_leastSquares_iff_kkt`, `reduced_uzawa_converges_of_step_lt` |
| Eq. (14) & PGA (`L511-543`) | Cone inf-sup vanishing under transpose kernel vectors & PGA supremizer enrichment | `hfConeInfSup`, `hfConeInfSup_eq_zero_of_kernel_vec`, `supremizerSubspace`, `exists_supremizer_in_enrichedSubspace` |
| Section 3.3, Algorithms 3–4 (`L544-662`) | EIM exactness, Empirical Quadrature decomposition, & PSD NNOMP Gramian | `eimSubmatrix`, `eim_exact_on_span`, `eqOnlineSpontVel`, `eqOnlineContactMatrix`, `eqOnlineDistVec`, `eqOnline_univ_unitWeights_exact`, `eqGramian`, `eqCorrelation`, `posSemidef_eqGramian` |
| Section 3.4 (`L664-673`) | ML-corrected ROM reconstruction & exact coordinate-drift recovery | `mlCorrectedVel`, `mlCorrectedVel_mem_span_and_exact_drift` |

### Appendix A: Greedy Algorithm and Parameter Identification for the Hertz Problem

| Source Reference (`paper.tex`) | Mathematical Statement / Object | Lean 4 Declaration (`Papers.arxiv_2605_04037.*`) |
|:--- |:--- |:--- |
| Appendix A.1, Step 1 (`L1083-1127`) | Hertz shape/pressure profiles in $L^2(\mathbb{R})$, $\lVert \lambda_{a,p} \rVert_{L^2}^2 = \frac{4}{3} a p^2$, unique Step-1 maximizer $(\overline{a}, \overline{p})$ | `hertzShape`, `hertzPressure`, `hertzShapeLp`, `hertzPressureLp`, `integral_hertzPressure_sq`, `hertzGreedyStep1_unique_maximizer` |
| Proposition 1 (`L1169-1216`) | Step-2 cone projection residual $\mathcal{F}(a,p) = p^2 G(a)$, critical ratio $\rho^\star \in (\frac{19}{50}, \frac{2}{5})$, counterexample for $\underline{a} < \rho^\star \overline{a}$, & sharp global maximizer $(\max(\underline{a}, \rho^\star \overline{a}), \overline{p})$ | `hertzOptimalK1`, `hertzStep2ProfileG`, `hertzStep2ResidualF`, `hertzStep2ResidualF_eq_cone_min`, `hertzGreedyCriticalRatio`, `hertzGreedyCriticalRatio_bounds`, `not_hertzGreedyStep2_always_lower_endpoint`, `hertzGreedyStep2_unique_maximizer`, `hertzGreedyStep2_lower_endpoint_iff` |
| Remark & error gap (`L1218-1229`) | Pointwise non-negative mCPG residual forces $k = 0$; strict positivity of 2-mode interior error | `hertz_mCPG_step2_unique_coeff_zero`, `hertz_two_mode_residual_pos` |
| Remark (`L1275-1278`) | Linear independence of $(\varphi_{\overline{a}}, \varphi_{\underline{a}})$ in $L^2(\mathbb{R})$ | `linearIndependent_hertzShapeLp_pair` |
| Definition & Proposition 2 (`L1279-1324`) | $J(u,v) = \langle \varphi_u, \varphi_v \rangle_{L^2(\mathbb{R})}$ & closed form via complete elliptic integrals $K(\rho), E(\rho)$ | `hertzOverlapJ`, `hertzOverlapJ_eq_inner_hertzShapeLp`, `hertzOverlapJ_eq_intervalIntegral`, `hertzOverlapJ_eq_trigIntegral`, `hertzOverlapJ_eq_completeElliptic`, `hertzOverlapJ_self` |
| Lemma 1 (`L1352-1373`) | Positive definiteness of Gram matrix $\mathbf{G}$ & $\mathcal{A}\mathcal{B} - \mathcal{C}^2 > 0$ | `hertzGramMatrix`, `posDef_hertzGramMatrix`, `hertzGramDet_pos` |
| Proposition 3 (`L1375-1478`) | Explicit cone-projection minimizers $\lambda_1(a,p), \lambda_2(a,p)$, non-negativity, interior positivity, & endpoint formulas | `hertzLambda1`, `hertzLambda2`, `hertzLambdas_endpoints`, `hertzLambdas_nonneg_and_interior_pos`, `hertzLambdas_unique_cone_minimizer` |
| Lemma 2 (`L1499-1537`) | Radial kernel $\eta_a(r)$, strict monotonicity on $[0, a)$, $\partial_a \varphi_a = \varphi_a \eta_a$, & integral formulas for $\mathcal{X}'(a), \mathcal{Y}'(a)$ | `hertzEta`, `strictMonoOn_hertzEta`, `hasDerivAt_hertzShape_param`, `hasDerivAt_hertzScalarX`, `hasDerivAt_hertzScalarY` |
| Lemma 3 (`L1539-1593`) | Overlap probability densities $p_a, q_a$, unique crossing radius $c \in (0, \underline{a})$, & strict expectation dominance | `hertzDensityP`, `hertzDensityQ`, `integral_hertzDensityP_and_Q_eq_one`, `existsUnique_hertzDensity_crossing`, `hertz_stochastic_order_Ico`, `hertz_stochastic_order` |
| Theorem A.1 (`L1595-1637`) | Strict increase of $a \mapsto R(a) = \lambda_1(a,p)/\lambda_2(a,p)$ on $(\underline{a}, \overline{a})$ | `hertzCoordRatio`, `hertzLambda_div_eq_hertzCoordRatio`, `strictMonoOn_hertzCoordRatio`, `strictMonoOn_hertzLambda_ratio` |
| Corollary 1 (`L1639-1655`) | Boundary limits $\lim_{a \downarrow \underline{a}} \lambda_1/\lambda_2 = 0$ and $\lim_{a \uparrow \overline{a}} \lambda_1/\lambda_2 = +\infty$ | `tendsto_hertzLambda_ratio_right_aMin`, `tendsto_hertzLambda_ratio_left_aMax` |
| Theorem A.2 (`L1661-1685`) | Unique & bijective identifiability of $(a, p) \in [\underline{a}, \overline{a}] \times (0, \infty)$ from $(\lambda_1(a,p), \lambda_2(a,p))$ | `injOn_hertzLambdas`, `bijOn_hertzLambdas_puncturedQuadrant` |
