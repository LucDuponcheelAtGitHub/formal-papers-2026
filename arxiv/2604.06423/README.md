# Formalization of `arXiv:2604.06423v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of Manu Upadhyaya's paper establishing weak sequential convergence of the Chambolle--Pock (primal-dual hybrid gradient) method in real Hilbert spaces for $0 < \theta \le 1/2$ (and, following Section 2 of the paper, throughout the full relaxation range $0 < \theta \le 1$), together with bonus ergodic $\mathcal{O}(1/k)$ duality-gap convergence results retained from `arXiv:2604.06423v1`.

## Formalization Notes

Source: Manu Upadhyaya, *"The Chambolle--Pock method converges weakly with $0 < \theta \le 1/2$ and $\tau\sigma\|L\|^{2} < 4\theta(2-\theta)/(1 - 2\theta + 9\theta^{2} - 4\theta^{3})$"*, `arXiv:2604.06423v2` (2026).

- **Relaxation range generalization**: Following the remark in Section 2 of `arXiv:2604.06423v2`, the main weak convergence theorem (`Papers.arxiv_2604_06423.weak_convergence_chambollePock`) is proved under `StrictParamCond` over the full interval $0 < \theta \le 1$, strictly generalizing Theorem 1.2's stated range $0 < \theta \le 1/2$.
- **Bonus ergodic duality-gap results from v1**: `Papers/arxiv_2604_06423/Convergence.lean` retains the ergodic $\mathcal{O}(1/k)$ duality-gap convergence theorems (`ergodic_dualityGap_le`, `ergodic_dualityGap_ereal_le`, `ergodic_dualityGap_isBigO`, `ergodic_dualityGap_ereal_toReal_isBigO`) from `arXiv:2604.06423v1` as bonus results.

## Source & Attribution

- **Title**: *The Chambolle--Pock method converges weakly with $0 < \theta \le 1/2$ and $\tau\sigma\|L\|^{2} < 4\theta(2-\theta)/(1 - 2\theta + 9\theta^{2} - 4\theta^{3})$*
- **Author(s)**: Manu Upadhyaya
- **Copyright**: Copyright © 2026 Manu Upadhyaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06423 (`arXiv:2604.06423v2`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

This formalization covers all definitions, auxiliary lemmas (Lemma 2.1, Lemma 2.3), Lyapunov estimates (Proposition 3.2, Proposition 3.3), and the main weak sequential convergence theorem (Theorem 1.2) of `arXiv:2604.06423v2` in real Hilbert spaces $\mathcal{H}$ and $\mathcal{G}$, plus bonus ergodic duality-gap results retained from `arXiv:2604.06423v1`:

1. **Weak Sequential Convergence** (Theorem 1.2, `weak_convergence_chambollePock`): For proper, convex, lower semicontinuous functions $f : \mathcal{H} \to \mathbb{R} \cup \{+\infty\}$ and $g : \mathcal{G} \to \mathbb{R} \cup \{+\infty\}$, bounded linear operator $L : \mathcal{H} \to \mathcal{G}$, nonempty KKT set, and step sizes $\tau, \sigma > 0$, $0 < \theta \le 1$ (generalizing Theorem 1.2's $0 < \theta \le 1/2$ per Section 2) with
   $$\tau\sigma\|L\|^{2} < \frac{4\theta(2-\theta)}{1 - 2\theta + 9\theta^{2} - 4\theta^{3}},$$
   the primal-dual sequence $(x^{k}, y^{k})$ converges weakly in $\mathcal{H} \times \mathcal{G}$ (and componentwise in $\mathcal{H}$ and $\mathcal{G}$) to a KKT point $(x^{\star}, y^{\star})$.
2. **Ergodic $\mathcal{O}(1/k)$ Duality Gap Convergence (bonus results retained from `arXiv:2604.06423v1`)** (`ergodic_dualityGap_le`, `ergodic_dualityGap_ereal_le`, `ergodic_dualityGap_isBigO`, `ergodic_dualityGap_ereal_toReal_isBigO`): Under the non-strict step-size condition
   $$\tau\sigma\|L\|^{2} \le \frac{4\theta(2-\theta)}{1 - 2\theta + 9\theta^{2} - 4\theta^{3}}$$
   with $\tau, \sigma > 0$ and $0 < \theta \le 1$, for any KKT point $(x^{\star}, y^{\star})$ the ergodic averages $(\bar{x}^{k}, \bar{y}^{k}) = \frac{1}{k}\sum_{i=1}^{k} (x^{i}, y^{i})$ lie in $\mathrm{dom}\,f \times \mathrm{dom}\,g^{*}$ for all $k \ge 1$ and satisfy
   $$0 \le \mathcal{D}_{x^{\star}, y^{\star}}(\bar{x}^{k}, \bar{y}^{k}) \le \frac{\mathcal{V}(0)}{k}.$$

## Module Organization

- `Papers/arxiv_2604_06423.lean` — Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2604_06423/Preliminaries.lean` — KKT optimality (`IsKKTPoint`, `kktSet`, `kktLpSet`), saddle-point Lagrangian (`lagrangian`) and duality gap (`dualityGap`, `realDualityGap`, finiteness on $\mathrm{dom}\,f \times \mathrm{dom}\,g^{*}$, nonnegativity, and ergodic Jensen inequality), primal-first Chambolle--Pock iteration (`chambollePockStep`, `chambollePockIter`, `IsChambollePockSeq`) and proximal subdifferential inclusions, step-size polynomial bounds (Lemma 2.1: `paramDenominator`, `ParamCond`, `StrictParamCond`), and the preconditioning operator $P$ (Lemma 2.3: `pdhgOperator`, `pdhgInner`, `pdhgNormSq`, `pdhgSeminorm`, `isMetricOperator_pdhgOperator`, `bijective_pdhgOperator`, `PDHGVec`, and weak convergence equivalence).
- `Papers/arxiv_2604_06423/Lyapunov.lean` — Uniform Lyapunov function $\mathcal{V}(k)$ (`lyapunov`), quadratic lower bound and nonnegativity (Proposition 3.2: `lyapunov_lower_bound`, `lyapunov_nonneg`), normalized operator $K$ (`normalizedOp`), descent coefficients $\eta_{\pm}$ (`etaPlus`, `etaMinus`), and the one-step Lyapunov descent inequality (Proposition 3.3: `lyapunov_inequality`).
- `Papers/arxiv_2604_06423/Convergence.lean` — Maximal monotonicity of the primal-dual KKT operator $A(x, y) = \partial f(x) \times \partial g^{*}(y) + (L^{*}y, -Lx)$ (`pdhgKKTOp`, `isMaximalMonotone_pdhgKKTOp`), convergence of $\mathcal{V}(k)$ and $\|(x^{k} - x^{\star}, y^{k} - y^{\star})\|_{P}$, increment vanishing, weak cluster point inclusion in the KKT set (`weakSeqClusterSet_subset_kktLpSet`), weak sequential convergence (Theorem 1.2, generalized to $0 < \theta \le 1$: `weak_convergence_chambollePock`), bonus telescoping duality-gap bound and $\mathcal{O}(1/k)$ ergodic convergence rate retained from `arXiv:2604.06423v1` (`sum_realDualityGap_succ_le`, `ergodic_dualityGap_le`, `ergodic_dualityGap_ereal_le`, `ergodic_dualityGap_isBigO`), and a non-degenerate quadratic witness in the small-$\theta$ regime $\theta = 1/2$ (`chambollePock_quadratic_witness`).
