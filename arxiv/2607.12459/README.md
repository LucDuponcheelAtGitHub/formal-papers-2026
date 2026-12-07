# Renormalisation of Inhomogeneous Random Graphs (`arXiv:2607.12459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Renormalisation of Inhomogeneous Random Graphs* by Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, and Frank den Hollander (`arXiv:2607.12459v1`, 2026-07-14; compiled source `RIHRG-final-14072026.tex`, lines 1–1700).

## Source & Attribution

- **Title**: *Renormalisation of Inhomogeneous Random Graphs*
- **Author(s)**: Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander
- **Copyright**: Copyright © 2026 Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12459 (`arXiv:2607.12459v1`, submitted 2026-07-14); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, and corollary in `RIHRG-final-14072026.tex` (13 numbered results plus Remark 8 on relative entropy monotonicity under greedy aggregation) is formalized in Lean 4 inside `namespace Papers.arxiv_2607_12459`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.
- Three genuine mathematical discrepancies identified in `arXiv:2607.12459v1` (`lem:entrbd2`, `cor:product-light`, and the missing lower-tail regularity in `thm2` / off-diagonal `lem:approx1`–`lem:approx2`) are documented in [Formalization Notes](#formalization-notes), accompanied by formal counterexamples (to literal `lem:entrbd2`, unrepaired `cor:product-light`, and unrepaired `thm2` / `lem:approx2`) and sharp repaired theorems verified on non-degenerate intended-domain witnesses.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2607_12459.Model` | Loopy inhomogeneous random graph ensembles (`Sym2 V → Bool`), exponential connection intensities, greedy aggregation, and iterated renormalisation pushforward laws (Sections 1.2–1.3, 2.1) |
| `Papers.arxiv_2607_12459.RelativeEntropy` | Edge and self-loop marginal laws, finite Boolean product KL tensorization, specific relative entropies `S^{≠}`, `S^{=}`, `Δ = S^{≠} + S^{=}`, and greedy contraction (Section 2.2, Remark 8) |
| `Papers.arxiv_2607_12459.Invariance` | Invariance lemmas `leminv`, `lemstable`, and `lemER` (Sections 1.3, 3.1) |
| `Papers.arxiv_2607_12459.EntropyBounds` | Relative entropy upper bounds (`lem:entrbd1`), repaired perturbation bounds (`lem:entrbd2` with `max`), and counterexamples to the literal `min` kernel (Sections 2.2–2.3) |
| `Papers.arxiv_2607_12459.LightTailed` | 1-sample, 2-sample, and U-statistic `L¹` LLNs and Theorem `thm1` (Sections 1.4, 3.2) |
| `Papers.arxiv_2607_12459.ProductLight` | Corollary `cor:product-light` (repaired general statement, unconditional `K^{≠} = 0` and `α > β` power-law cases, counterexamples, and Pareto witness; Sections 1.4, 3.3) |
| `Papers.arxiv_2607_12459.StableAttraction` | Power-law tails, polynomial lower-tail condition `HasPolyLowerTail`, moment threshold `0 < E[X^β] < ∞ ↔ β < α`, scaled positive `γ`-stable laws, and rescaled block-power laws |
| `Papers.arxiv_2607_12459.StableDomain` | Characteristic-function, weak, and CDF convergence to the positive `γ`-stable law, uniform upper-tail lower bounds, and uniform negative moments under `HasPolyLowerTail` |
| `Papers.arxiv_2607_12459.StableCoupling` | Quantile coupling on `(ℕ → ℝ, unifSeqMeasure)` and Appendix A lemmas `lem:ht.coupling`, `lem:ht.negmom`, `lem:ht.graph-laws` |
| `Papers.arxiv_2607_12459.HeavyTailedBounds` | Three-region `L¹` convergence estimates for the heavy-tailed edge and self-loop kernels (Section 3.4) |
| `Papers.arxiv_2607_12459.HeavyTailed` | Lemmas `lem:approx1`, `lem:approx2`, repaired Theorem `thm2` under `HasPolyLowerTail`, and intended-domain Pareto witness `thm2_pareto_witness` (Sections 1.4, 3.4) |
| `Papers.arxiv_2607_12459.HeavyTailedCounterexample` | Explicit logarithmic-cusp heavy-tailed measure directly disproving unrepaired `thm2` and `lem:approx2` uniformly over all couplings |

## Correspondence to Compiled Source

| Paper item (`RIHRG-final-14072026.tex`) | Lean declaration(s) in `Papers.arxiv_2607_12459` |
| --- | --- |
| Lemma `leminv` (L228–235) | `leminv_greedyRenorm`, `leminv_greedyRenormIter` |
| Lemma `lemstable` (L240–255) | `stdPosStableMeasure_map_sum_rescale`, `lemstable_annealed_invariance`, `lemstable_annealed_invariance_iter` |
| Lemma `lemER` (L259–270) | `lemER_weight_avg`, `lemER_homogeneousGraphMeasure`, `lemER_greedyRenorm_invariance` |
| Theorem `thm1` (L350–378) | `thm1`, `thm1_pi` |
| Corollary `cor:product-light` (L380–396) | `cor_product_light` (repaired), `cor_product_light_exact`, `cor_product_light_powerLaw`, `cor_product_light_unrepaired_counterexample`, `cor_product_light_pareto_witness` |
| Theorem `thm2` (L414–430) | `thm2` (repaired), `thm2_of_nonneg`, `thm2_pareto_witness`, `thm2_unrepaired_counterexample` |
| Remark 8 (Section 1.5) | `klDiv_greedyRenorm_le` |
| Lemma `lem:entrbd1` (L706–718) | `toReal_binaryKL_expConnProb_le_entrbd1Kernel`, `specificEdgeKL_le_edgeEntrbd1`, `specificLoopKL_le_loopEntrbd1` |
| Lemma `lem:entrbd2` (L750–767) | `abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel`, `abs_specificEdgeKL_sub_le_edgeEntrbd2`, `abs_specificLoopKL_sub_le_loopEntrbd2` (repaired); `entrbd2KernelMin_counterexample`, `edgeEntrbd2Min_counterexample`, `loopEntrbd2Min_counterexample` |
| Lemma `lem:approx1` (L1039–1053) | `lem_approx1_edge` (repaired under `HasPolyLowerTail`), `lem_approx1_loop` |
| Lemma `lem:approx2` (L1324–1339) | `lem_approx2_edge` (repaired under `HasPolyLowerTail`), `lem_approx2_loop` |
| Lemma `lem:ht.coupling` (L1413–1438) | `lem_ht_coupling_i`, `lem_ht_coupling_ii_quantile`, `lem_ht_coupling_iii`, `lem_ht_coupling_iii_eval` |
| Lemma `lem:ht.negmom` (L1454–1473) | `lem_ht_negmom`, `integral_rpow_neg_stdPosStableMeasure` |
| Lemma `lem:ht.graph-laws` (L1510–1539) | `lem_ht_graph_laws`, `lem_ht_graph_laws_bind` |

## Formalization Notes

Source: Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, *Renormalisation of Inhomogeneous Random Graphs*, `arXiv:2607.12459v1` (2026-07-14), `RIHRG-final-14072026.tex` (compiled lines 1–1700).

### 1. Minimum instead of maximum in Lemma `lem:entrbd2` (Section 2.3, L763 & L782)

- **Location**: `RIHRG-final-14072026.tex`, Section 2.3 (`ss.pertrelentr`), Lemma `lem:entrbd2`, display `(\heartsuit_2)` (line 763) and proof (line 782).
- **Discrepancy**: The first term of the perturbation kernel $\zeta(a, b, c)$ in $(\heartsuit_2)$ (line 763) is written with a minimum ($\wedge$) rather than a maximum ($\vee$):
  $$\frac{1}{c}\Big(\mathrm{e}^{-(a \wedge c)}[1 \wedge |a - c|] \wedge \mathrm{e}^{-(b \wedge c)}[1 \wedge |b - c|]\Big).$$
  In the proof (line 782), the two-sided bound
  $$-\frac{(V - \tilde U)^2}{1 - V} \le (1 - U)\log\frac{1 - U}{1 - V} - (1 - \tilde U)\log\frac{1 - \tilde U}{1 - V} + (U - \tilde U) \le \frac{(V - U)^2}{1 - V}$$
  yields an upper bound on the absolute value with $\max((V - U)^2, (V - \tilde U)^2)$ (and hence $\vee$ in the displayed first term of $\zeta(a, b, c)$), not $\min((V - U)^2, (V - \tilde U)^2)$.
- **Counterexample**: Setting $b = c = 2^{-13}$ and $a = 1$ makes the $\min$ term vanish while $|H(\mathrm{Ber}(1-\mathrm{e}^{-a}) \mid \mathrm{Ber}(1-\mathrm{e}^{-c})) - H(\mathrm{Ber}(1-\mathrm{e}^{-b}) \mid \mathrm{Ber}(1-\mathrm{e}^{-c}))| > 5/2 > 2 > \zeta_{\min}(1, c, c)$. Formalized in `Papers/arxiv_2607_12459/EntropyBounds.lean` as `entrbd2KernelMin_counterexample`, `edgeEntrbd2Min_counterexample`, and `loopEntrbd2Min_counterexample` (on `Fin 2`).
- **Repair**: Replacing $\wedge$ by $\max$ (`entrbd2Kernel`, `edgeEntrbd2`, `loopEntrbd2`) makes Lemma `lem:entrbd2` hold unconditionally (`abs_toReal_binaryKL_expConnProb_sub_le_entrbd2Kernel`, `abs_specificEdgeKL_sub_le_edgeEntrbd2`, `abs_specificLoopKL_sub_le_loopEntrbd2`) and preserves all downstream arguments in Section 3.4.

### 2. Missing positivity condition `0 < E[g^{≠}(X_1, X_1')]` in Corollary `cor:product-light` (Section 1.4, L380–396 & Section 3.3, L967–971)

- **Location**: `RIHRG-final-14072026.tex`, Section 1.4 (`ss.theorems`), Corollary `cor:product-light` (lines 380–396) and its proof in Section 3.3 (lines 967–971).
- **Discrepancy**: For general bounded perturbations $|g^{\neq}(x, y) - B(xy)^\beta| \le K^{\neq}$ with $K^{\neq} > 0$, the assumption $0 < \mathbb{E}_X[X_1^\beta] < \infty$ guarantees finiteness $\mathbb{E}_X[g^{\neq}(X_1, X_1')] < \infty$ (line 969) but does not guarantee strict positivity $0 < \mathbb{E}_X[g^{\neq}(X_1, X_1')]$ required by $(\Box)$ in Theorem `thm1` (line 356) when $X_1$ has bounded support.
- **Counterexamples**: With $X_i \sim \mathrm{UNIF}[0, 1]$ and $B = \beta = C = K^{\neq} = K^{=} = 1$:
  1. Continuous intensities $g^{\neq}(x, y) = \max(0, xy - 1)$ and $g^{=}(x) = x$ satisfy all hypotheses of `cor:product-light` (including $0 < \mathbb{E}_X[X_1] = 1/2 < \infty$), yet $\mathbb{E}_X[g^{\neq}(X_1, X_1')] = 0$, so $(\Box)$ fails (`cor_product_light_unrepaired_counterexample_continuous` in `Papers/arxiv_2607_12459/ProductLight.lean`).
  2. Symmetric measurable intensities $g^{\neq}(x, y) = x^2 + 1$ if $x = y$ and $\max(0, xy - 1)$ otherwise, with $g^{=}(x) = \max(0, x - 1)$, satisfy all hypotheses of `cor:product-light`, yet $q^{\neq} = q^{=} = 0$ and the expected specific relative entropy equals $\infty$ for every block size $m \ge 2$ and every $L \ge \ell$, falsifying both $(\Box)$ and the convergence conclusion of `thm1` (`cor_product_light_unrepaired_counterexample`).
- **Repair**: Adding $0 < \mathbb{E}_X[g^{\neq}(X_1, X_1')]$ repairs the general corollary (`cor_product_light`). Both the exact product-kernel case $K^{\neq} = 0$ (`cor_product_light_exact`) and the power-law clause $\mathbb{P}(X_1 > x) \sim A x^{-\alpha}$ with $\alpha > \beta$ (`cor_product_light_powerLaw`, for arbitrary $K^{\neq} \ge 0$) hold unconditionally without this extra hypothesis, as verified on the Pareto witness `cor_product_light_pareto_witness`.

### 3. Missing lower-tail regularity near `0` in Theorem `thm2` and off-diagonal `lem:approx1`–`lem:approx2` (Section 1.4, L414–430 & Section 3.4, L1039–1369)

- **Location**: `RIHRG-final-14072026.tex`, Section 1.4 (`ss.theorems`), Theorem `thm2` (lines 414–430), and Section 3.4 (`ss.thmheavy`), Lemmas `lem:approx1` (lines 1039–1053, proof lines 1220–1255) and `lem:approx2` (lines 1324–1339, proof lines 1360–1369).
- **Discrepancy**: Theorem `thm2` assumes only the upper-tail asymptotic $\mathbb{P}(X_1 > x) \sim A x^{-\alpha}$ as $x \to \infty$, absolute continuity of the law of $X_1$, and the perturbation bounds $(\blacksquare)$, without any control on the lower tail $\mathbb{P}(X_1 \le t)$ as $t \downarrow 0$. In the relative-entropy bounds of Section 3.4 (`entrbd1Kernel` and `entrbd2Kernel`), the reciprocal term $1 / c_{IJ}^{\neq} = 1 / (\delta Y_I Y_J)$ always has finite expectation by Lemma `lem:ht.negmom`, whereas controlling the large-target exponentially damped term $\mathrm{e}^{-B \hat{X}^{(\ell)}_I \hat{X}^{(\ell)}_J} (\delta Y_I Y_J)$ on $\{c_{IJ}^{\neq} > M\}$ when one endpoint weight is large and the other is near $0$ (bounded in `HeavyTailedBounds.lean` by $C(1 + (\hat{X}^{(\ell)}_I)^{-1} + (\hat{X}^{(\ell)}_J)^{-1})$ and mirrored by the lower bound $c\,\mathrm{e}^{-a} - 2 \le D_{\mathrm{KL}}(\mathrm{Ber}(1-\mathrm{e}^{-a}) \parallel \mathrm{Ber}(1-\mathrm{e}^{-c}))$ in `HeavyTailedCounterexample.lean`) requires uniform integrability of negative moments of the rescaled block-power weights $\hat{X}^{(\ell)}_I$. This fails if $X_1$ has a sufficiently heavy logarithmic cusp near $0$.
- **Counterexample**: Let $\mu$ (`logCuspHeavyMeasure` in `Papers/arxiv_2607_12459/HeavyTailedCounterexample.lean`) be the absolutely continuous probability measure on $(0, \infty)$ with density $(2 x (\log x)^2)^{-1}$ on $(0, \mathrm{e}^{-1})$ and $\frac{1}{4} x^{-3/2}$ on $[1, \infty)$. Then $\mu$ satisfies every literal hypothesis of `thm2` with $\alpha = 1/2 < \beta = 1$, $A = 1/2$, $B = C = K^{\neq} = K^{=} = 1$, $g^{\neq}(x, y) = xy$, and $g^{=}(x) = x$, yet for every block size $m \ge 2$, every scale $\ell \in \mathbb{N}$, every $\delta > 0$, $\eta \ge 0$, and every coupling $(X, Y)$ of i.i.d. $\mu$-distributed weights with i.i.d. standard positive $(1/2)$-stable weights,
  $$\sup_{L \ge \ell} \mathbb{E}\!\left[\Delta\Big(P(G^{(\ell)}[X]), P(G_{\ell, 1/2, \delta, \eta}[Y])\Big)\right] = \infty$$
  (`iSup_lintegral_totalSpecificKLENNReal_logCusp_eq_top` and `thm2_unrepaired_counterexample`). Because $g^{\neq}(x, y) = xy$ and $g^{=}(x) = x$ are exact product intensities, the renormalised and block-power models coincide identically on this witness (so the `lem:approx1` discrepancy is identically $0$), and `thm2_unrepaired_counterexample` directly refutes unrepaired `thm2` and `lem:approx2` uniformly over all couplings (unrepaired `lem:approx1` fails similarly on `logCuspHeavyMeasure` for nonzero bounded perturbations such as $g^{\neq}(x, y) = xy + 1$).
- **Repair**: Imposing polynomial lower-tail regularity near $0$, namely $\mathbb{P}(X_1 \le x) \le C_0 x^\kappa$ on $(0, \delta_0]$ for some $\kappa, \delta_0, C_0 > 0$ (`HasPolyLowerTail μ κ`, automatically satisfied whenever $X_1$ is bounded away from $0$ or has a bounded density near $0$), yields uniform negative moments of the rescaled block-power weights (`eventually_integrable_and_integral_rpow_neg_rescaledBlockPowerLaw`) and restores the off-diagonal approximation lemmas `lem_approx1_edge` and `lem_approx2_edge`, as well as Theorem `thm2` (`thm2`, `thm2_of_nonneg`), verified on the intended-domain Pareto witness `thm2_pareto_witness`; the self-loop lemmas `lem_approx1_loop` and `lem_approx2_loop` hold unconditionally without `HasPolyLowerTail`.
