# Lean 4 Formalization of *An FKN Theorem for the Binary Grassmann Scheme* (`arXiv:2608.11320v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains an unconditional Lean 4 formalization of Yuval Filmus, Anqi Li, and Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme* (`arXiv:2608.11320v1`). Every definition, intermediate lemma, Appendix A bilinear-scheme reduction, the main Grassmann FKN theorem (`Papers.arxiv_2608_11320.main_theorem`, with explicit constant $C = 12288$), and the Section 4 degree-$2$ Boolean construction are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. Three zero-function boundary statements in Section 3.3 (`claim:get_zoom_in_to_1`, `claim:get_zoom_ot_to_1`, and `lem:most_are_close_to_1`) are addressed with formal counterexamples and sharp repairs under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *An FKN Theorem for the Binary Grassmann Scheme*
- **Author(s)**: Yuval Filmus, Anqi Li, Dor Minzer
- **Copyright**: Copyright © 2026 Yuval Filmus, Anqi Li, Dor Minzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11320 (`arXiv:2608.11320v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers & Scope

- **Canonical shared carriers**: Built directly over shared Grassmann and bilinear-scheme infrastructure:
  - `PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount`
  - `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme`
  - `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannAdjacency`
  - `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDuality`
  - `PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDegreeOne`
  - `PaperLib.Analysis.BooleanFunction.BilinearSchemeFourier`
  - `PaperLib.Analysis.BooleanFunction.BilinearHypercontractivity`
- **Section 4 discussion**: The paper's concrete degree-$2$ Boolean construction (`main.tex:674-681`) is formalized in full (`deg2CounterexamplePoint`, `deg2CounterexampleHyperplane`, `deg2CounterexampleFun`). The informal open problem in Section 4 (`main.tex:681`) proposing a degree-$d$ generalization of `lem:almost_constnat_absolute` is stated as an open conjecture in the paper without proof.

## Formalization Notes

During formal verification of `arXiv:2608.11320v1` (`main.tex`), three boundary-case discrepancies were identified in Section 3.3 (each triggered at the zero function $f \equiv 0$, which satisfies all standing Boolean and $\mathbb{E}[f] \le 1/2$ assumptions). Each has a formal counterexample and a sharp repair in [`ZoomingIn.lean`](Papers/arxiv_2608_11320/ZoomingIn.lean) restoring the full downstream proof of `Papers.arxiv_2608_11320.main_theorem`:

1. **Claim `claim:get_zoom_in_to_1` (`main.tex:449-455`, `arXiv:2608.11320v1`)**: The literal statement requires $|\mathcal{X}| = \xi \mathbb{E}[f] \frac{2^n - 1}{2^\ell - 1}$ without $\mathcal{X} \neq \emptyset$. At $f \equiv 0$ and $\mathcal{X} = \emptyset$, all hypotheses hold (including $\mathbb{E}[f] \le 1/2$) while $\exists x \in \emptyset$ fails (`Papers.arxiv_2608_11320.claim_get_zoom_in_to_1_disproof`). In addition, for $f \not\equiv 0$ the expression $\xi \mathbb{E}[f] \frac{2^n - 1}{2^\ell - 1}$ need not be an integer, and Lemma `lem:most_are_close_to_1` applies the claim with a cardinality lower bound. The sharp repair `Papers.arxiv_2608_11320.zoom_in_points` adds `𝒳.Nonempty` and replaces `=` with $\le$.
2. **Claim `claim:get_zoom_ot_to_1` (`main.tex:486-492`, `arXiv:2608.11320v1`)**: Dually, at $f \equiv 0$ and $\mathcal{W} = \emptyset$, all hypotheses hold while $\exists W \in \emptyset$ fails (`Papers.arxiv_2608_11320.claim_get_zoom_ot_to_1_disproof`). The sharp repair `Papers.arxiv_2608_11320.zoom_in_hyperplanes` adds `𝒲.Nonempty` and replaces `=` with $\le$.
3. **Lemma `lem:most_are_close_to_1` (`main.tex:511-519`, `arXiv:2608.11320v1`)**: The literal statement asserts strict inequalities $|\mathcal{X}_\delta(f) \setminus \mathcal{X}_{1 - 2\delta}(f)| < \xi \mathbb{E}[f] 2^{n - \ell}$ and $|\mathcal{W}_\delta(f) \setminus \mathcal{W}_{1 - 2\delta}(f)| < \xi \mathbb{E}[f] 2^{\ell}$, which fail as $0 < 0$ when $f \equiv 0$ (`Papers.arxiv_2608_11320.lem_most_are_close_to_1_disproof`). The sharp repair `Papers.arxiv_2608_11320.most_are_close_to_1` replaces $<$ with $\le$, which suffices for Section 3.4 (`main.tex:576, 585`) and `Papers.arxiv_2608_11320.main_theorem`.

## Module Architecture

- [`../arxiv-2608.11320.lean`](Papers/arxiv_2608_11320/) — root umbrella module exporting all nine paper modules.
- [`Basic.lean`](Papers/arxiv_2608_11320/Basic.lean) — uniform expectation `expect`, normalized $L^2$ inner product `probInner`, norms `l1Norm`, `l2NormSq`, `l2Norm`, variance `variance`, Cauchy–Schwarz, and Boolean variance inequalities (`main.tex:123-129`).
- [`Projections.lean`](Papers/arxiv_2608_11320/Projections.lean) — orthogonal projections `projLeOne`, `projEqOne`, `projEqZero`, harmonic point-indicator expansion, and the Grassmann Poincaré inequality `poincare_grassmann`.
- [`Counting.lean`](Papers/arxiv_2608_11320/Counting.lean) — point and hyperplane incidence counts (`card_grassmannian_mem`, `card_grassmannian_two_mem`, `card_grassmannian_le_hyperplane`, `card_grassmannian_le_two_hyperplanes`, `card_grassmannian_mem_and_le_hyperplane`), `zPoints`, `zHyperplanes`, and second-moment inequalities (`second_moment_points`, `second_moment_hyperplanes`).
- [`GlobalMeasures.lean`](Papers/arxiv_2608_11320/GlobalMeasures.lean) — conditional measures `muPoint`, `muHyperplane`, $(1, \eta)$-globalness `IsOneGlobal`, heavy sets `XEta`, `WEta`, covering event `eventEta`, and residual `hEta` (`main.tex:359-390`).
- [`Stability.lean`](Papers/arxiv_2608_11320/Stability.lean) — fixed-dimension $L^1$ stability (`weakStabilityConst`, `stability_weak`, `expect_le_or_ge_of_near_deg_one`), random $t$-restrictions (`TRestriction`, `restrictFun`, `restrictFunSpace`, `restrictFun_mem_inclSubspace_one`), random-restriction variance control (`restDelta`, `expect_rests_delta_le`, `variance_le_of_l1_dist_deg_one`), and dimension-independent constant-proximity (`almost_constant_absolute`).
- [`BilinearReduction.lean`](Papers/arxiv_2608_11320/BilinearReduction.lean) — full-rank bilinear lift `bilinLift`, full-rank density `bilinRankDensity`, `three_fourths_le_bilinRankDensity`, `bilinExpect_bilinLift`, $(1, \eta)$-pseudorandomness transfer (`bilinLift_isLevelOnePseudorandom`), and bilinear level-$1$ hypercontractivity (`bilinear_level_one_ineq`).
- [`GlobalHypercontractivity.lean`](Papers/arxiv_2608_11320/GlobalHypercontractivity.lean) — hyperplane averaging operator `hyperplaneAvgOp`, Appendix A.1 Fourier-analytic identities (`\label{eq:6}`–`\label{eq:9}`), level-$1$ Grassmann global hypercontractivity (`l2NormSq_projLeOne_le_of_isOneGlobal`), `hEta_isOneGlobal`, and `l2Norm_hEta_le`.
- [`ZoomingIn.lean`](Papers/arxiv_2608_11320/ZoomingIn.lean) — heavy difference sets `diffXEta`, `diffWEta`, boundary disproofs and sharp repairs (`claim_get_zoom_in_to_1_disproof`, `zoom_in_points`, `claim_get_zoom_ot_to_1_disproof`, `zoom_in_hyperplanes`, `lem_most_are_close_to_1_disproof`, `most_are_close_to_1`), and heavy-set size bounds (`card_XEta_mul_prob_le`, `card_WEta_mul_prob_le`, `card_XEta_WEta_le`).
- [`MainTheorem.lean`](Papers/arxiv_2608_11320/MainTheorem.lean) — exact Filmus–Ihringer degree-$1$ classification `boolean_degree_one_exact`, Boolean rounding `boolRound` / `boolRound_closest`, main Grassmann FKN theorem `main_theorem`, joint non-vacuity witness `main_theorem_nonvacuous`, and the Section 4 degree-$2$ Boolean construction (`deg2CounterexamplePoint`, `deg2CounterexampleHyperplane`, `deg2CounterexampleFun`).

## Source-to-Lean Map

All declarations below reside in `namespace Papers.arxiv_2608_11320` unless qualified by an upstream `PaperLib` namespace.

| Paper Item | Label / Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Degree-$\le i$ space $J_{\le i}$, $P_{\le 1}$ | Def., `main.tex:119-121` | `GrassmannScheme.inclSubspace`, `projLeOne` |
| Inner product, $L_p$ norms, variance | `main.tex:123-129` | `expect`, `probInner`, `l1Norm`, `l2NormSq`, `l2Norm`, `variance` |
| Exact degree-$1$ Boolean theorem | `\label{thm:exact}`, `main.tex:135-141` | `boolean_degree_one_exact` |
| Main Grassmann FKN theorem | `\label{thm:main}`, `main.tex:147-158` | `main_theorem`, `main_theorem_nonvacuous`, `boolRound`, `boolRound_closest` |
| Dimension-free constant-proximity | `\label{lem:almost_constnat_absolute}`, `main.tex:177-183` | `almost_constant_absolute` |
| Harmonic space $J_{= i}$, $P_{= 1}$, $P_{= 0}$ | Def., `main.tex:199-201` | `GrassmannScheme.harmonicSubspace`, `projEqOne`, `projEqZero` |
| Grassmann Poincaré inequality | `\label{fact:poincare}`, `main.tex:204-207` | `poincare_grassmann` |
| Second-moment incidence bounds | `\label{claim:second-moment-bounds}`, `main.tex:209-244` | `zPoints`, `zHyperplanes`, `second_moment_points`, `second_moment_hyperplanes` |
| Weak fixed-dimension stability | `\label{lem:weak}`, `main.tex:250-266` | `weakStabilityConst`, `stability_weak` |
| Fixed-dimension average dichotomy | `\label{lem:close_to_constant}`, `main.tex:268-282` | `expect_le_or_ge_of_near_deg_one` |
| $t$-restrictions and restricted fun | Defs., `main.tex:286-300` | `TRestriction`, `restrictFun`, `restrictFunSpace` |
| Restriction preserves $J_{\le 1}$ | `\label{fact:rest_deg_1}`, `main.tex:302-308` | `restrictFun_mem_inclSubspace_one` |
| Random restrictions almost constant | `\label{lem:rests_are_constants}`, `main.tex:310-324` | `restDelta`, `expect_rests_delta_le` |
| Variance from $L^1$ degree-$1$ distance | `\label{lem:almost_constant}`, `main.tex:326-341` | `variance_le_of_l1_dist_deg_one` |
| Conditional measures $\mu_x, \mu_W$ | Def., `main.tex:359-362` | `muPoint`, `muHyperplane` |
| $(1, \eta)$-globalness | Def., `main.tex:363-366` | `IsOneGlobal` |
| Grassmann level-$1$ hypercontractivity | `\label{thm:lvl_1_ineq}`, `main.tex:369-378` | `l2NormSq_projLeOne_le_of_isOneGlobal_two`, `l2NormSq_projLeOne_le_of_isOneGlobal` |
| Heavy sets, event $E_\eta$, residual $h_\eta$ | `main.tex:380-390` | `XEta`, `WEta`, `eventEta`, `hEta` |
| $h_\eta$ is $(1, \eta)$-global | `\label{claim:h_global}`, `main.tex:391-396` | `hEta_isOneGlobal` |
| Residual $L^2$ bound for $h_\eta$ | `\label{claim:h_close_to_0}`, `main.tex:406-446` | `l2Norm_hEta_le` |
| Zoom-in points (boundary disproof + repair) | `\label{claim:get_zoom_in_to_1}`, `main.tex:449-484` | `claim_get_zoom_in_to_1_disproof`, `zoom_in_points` |
| Zoom-in hyperplanes (boundary disproof + repair) | `\label{claim:get_zoom_ot_to_1}`, `main.tex:486-507` | `claim_get_zoom_ot_to_1_disproof`, `zoom_in_hyperplanes` |
| Almost all chunks near $1$ (disproof + repair) | `\label{lem:most_are_close_to_1}`, `main.tex:511-524` | `diffXEta`, `diffWEta`, `lem_most_are_close_to_1_disproof`, `most_are_close_to_1` |
| Heavy-set size bounds | `\label{lem:trivial_upper_bound_on_sizes}`, `main.tex:528-546` | `card_XEta_mul_prob_le`, `card_WEta_mul_prob_le`, `card_XEta_WEta_le` |
| Section 4 degree-$2$ Boolean construction | `main.tex:674-681` | `deg2CounterexamplePoint`, `deg2CounterexampleHyperplane`, `deg2CounterexamplePoint_mem_hyperplane_iff`, `deg2CounterexampleFun`, `deg2CounterexampleFun_zero_or_one`, `deg2CounterexampleFun_mem_inclSubspace_two`, `deg2CounterexampleFun_nontrivial` |
| Bilinear lift & pseudorandomness transfer | `\label{fact:global}`, `main.tex:689-717` | `colSpan`, `bilinLift`, `bilinRankDensity`, `bilinExpect_bilinLift`, `bilinLift_isLevelOnePseudorandom` |
| Bilinear level-$1$ hypercontractivity | `\label{lem:lvl_1_bilinear}`, `main.tex:720-725` | `bilinear_level_one_ineq` |
| Appendix A.1 hyperplane averaging identities | `\label{eq:6}`–`\label{eq:9}`, `main.tex:727-843` | `hyperplaneAvgOp`, `hyperplaneAvgOp_eq_expect_add`, `walshFourier_bilinLift_rankOne`, `l2NormSq_hyperplaneAvgOp_projEqOne_le`, `l2NormSq_projEqOne_le_bilin` |
