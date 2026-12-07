# Heavy Tailed Homogeneous Structural Causal Models (`arXiv:2604.04118`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four statement discrepancies were identified while formalizing Vishal Routh and Shuyang Bai, *Heavy Tailed Homogeneous Structural Causal Models* (`main.tex`, `arXiv:2604.04118`). Each item is paired with a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Inheritance of Coordinate Deletion Monotonicity Along a DAG

- **Source location**: Section 3.1, Definition 1 (Property 5, lines 173–177), line 197, and Supplementary Material lines 630 & 682.
- **Note**: Property 5 requires each local structural function $f_{\mathrm{pa}(i)}$ to satisfy coordinate deletion monotonicity ($f_{\mathrm{pa}(i)}(x) \ge f_{\mathrm{pa}(i)}(\sum_{j \in J} x_j \mathbf{e}_j)$ for every nonempty subset $J$), and line 197 states that each recursively composed ancestral aggregation map $F_{\mathrm{An}(i)}$ inherits Properties 1–5 from the local structural functions. Coordinate deletion monotonicity alone is not closed under composition along a directed acyclic graph, and the proof steps at lines 630 and 682 rely on the uninherited inequality $X_i \ge F_{hi}\varepsilon_h$.
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_deletionMono_not_preserved`): On the 3-node chain $0 \to 1 \to 2$ (`V = Fin 3`), define $f_{\mathrm{pa}(0)}(z) = z$, $f_{\mathrm{pa}(1)}(x, z) = x + z$, and
  $$f_{\mathrm{pa}(2)}(x, z) = \max(x, z) + \mathbf{1}_{x + z > 0}\,\frac{1000\,x^4 z^4}{(x + z)^7}.$$
  Each local structural function is non-negative, vanishes only at the origin, is continuous, is positively 1-homogeneous, and satisfies coordinate deletion monotonicity (`IsLocalStructuralFn`). However, for the composed map $F_{\mathrm{An}(2)}(\varepsilon_0, \varepsilon_1, \varepsilon_2) = f_{\mathrm{pa}(2)}(f_{\mathrm{pa}(1)}(\varepsilon_0, \varepsilon_1), \varepsilon_2)$ and subset $J = \{1, 2\}$,
  $$F_{\mathrm{An}(2)}(2, 1, 1) = 3 + \frac{81000}{16384} < 1 + \frac{1000}{128} = F_{\mathrm{An}(2)}(0, 1, 1).$$
- **Formalization resolution**: `HTHSCM` in [`Defs.lean`](Papers/arxiv_2604_04118/Defs.lean) adopts Definition 1 literally via `IsLocalStructuralFn` (coordinate deletion monotonicity without imposing coordinatewise monotonicity `IsCoordMono`), and all asymptotic and identifiability theorems (Lemmas 6, 9, 13, 14, Theorem 7, and repaired Proposition 10) are proved unconditionally under Definition 1 directly via vague convergence (`vagueTendsto_iidAxisTailMeasure`, Lemma 12). Separately, [`Defs.lean`](Papers/arxiv_2604_04118/Defs.lean) proves that coordinatewise monotonicity (`IsCoordMono`) *is* preserved under DAG composition (`ancestralAgg_coordMono`) and implies coordinate deletion monotonicity (`ancestralAgg_coordDeletionMono`), and all Section 3.2 examples satisfy `IsCoordMono`.

### 2. Ancestral Impulse-Responses in the $\ell_p$ Model on Multi-Path DAGs

- **Source location**: Section 3.2, Example 3 ($\ell_p$ Model, lines 298 and 303–312).
- **Note**: For $f_{\mathrm{pa}(i)}(x_{\mathrm{pa}(i)}, z) = \|((c_{hi} x_h)_{h \in \mathrm{pa}(i)}, z)\|_p$ with $p \in (0, \infty)$, the text states that the AIR entries $F_{hi}$ coincide with the linear SCM formula $\sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u,v) \in \pi} c_{uv}$ for $h \in \mathrm{an}(i)$. Because $\ell_p$-aggregation combines parallel path contributions via $p$-norms rather than sums when $p \ne 1$, the exact AIR entry for $h \in \mathrm{an}(i)$ is
  $$F_{hi} = \left(\sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u, v) \in \pi} c_{uv}^p\right)^{1/p}.$$
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_lp_air_ne_linear`): On the 4-node diamond DAG (`V = Fin 4`, edges $0 \to 1$, $0 \to 2$, $1 \to 3$, $2 \to 3$) with unit edge weights $c_{uv} = 1$ (where both the $\ell_2$ and linear local functions satisfy `IsLocalStructuralFn`), there are two directed paths from $0$ to $3$, yielding $F_{0,3} = \sqrt{2} \ne 2$.
- **Formalization resolution**: [`LpAndNonVacuity.lean`](Papers/arxiv_2604_04118/LpAndNonVacuity.lean) establishes the general identity $F_{hi}^p = \sum_{\pi \in \mathcal{P}_{hi}} \prod_{(u,v) \in \pi} c_{uv}^p$ (`ancestralAgg_lp_rpow_single`) as well as agreement with the linear formula when $p = 1$ (`ancestralAgg_lp_single_of_p_eq_one`) or when at most one directed path connects $h$ to $i$ (`ancestralAgg_lp_single_of_subsingleton_walk`).

### 3. Missing $\alpha$-th Power (and Necessary Input $\alpha$) in Recursive AIR Recovery

- **Source location**: Section 5, Algorithm 1 (lines 431–446) and Proposition 10 (lines 472–499; cf. Supplementary Material line 694).
- **Note**: Lemma 6 (line 361) establishes $\Gamma^*_{ij} = \sum_{h \in \mathrm{An}(i) \cap \mathrm{An}(j)} \widetilde{F}_{hi}^\alpha$. For $i \in \mathrm{De}(j)$, $\mathrm{An}(i) \cap \mathrm{An}(j) = \mathrm{An}(j) = \{j\} \cup \mathrm{an}(j)$, giving $\Gamma^*_{ij} = \widetilde{F}_{ji}^\alpha + \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}^\alpha$. Algorithm 1 line 441 (and lines 482, 492 in Proposition 10) omits the exponent $\alpha$, writing $\widetilde{F}_{ji} \gets \Gamma^*_{ij} - \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}$ instead of
  $$\widetilde{F}_{ji} \gets \left(\Gamma^*_{ij} - \sum_{k \in \mathrm{an}(j)} \widetilde{F}_{ki}^\alpha\right)^{1/\alpha}.$$
  Consequently, $\widetilde{F}$ is not identifiable from $\boldsymbol{\Gamma}^*$ alone without knowledge of the tail index $\alpha$: e.g., on $0 \to 1$ with standardized AIRs $\widetilde{F}_{0,1} = 1/2$ at $\alpha = 1$ vs. $\widetilde{F}_{0,1} = 1/\sqrt{2}$ at $\alpha = 2$, both yield the identical matrix $\Gamma^*_{1,0} = 1/2$, while the unpowered recursion recovers $(\widetilde{F}_{ji}^\alpha)$ rather than $(\widetilde{F}_{ji})$.
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_alg_unpowered_update`): On the 2-node DAG $0 \to 1$ (`V = Fin 2`) with unit linear weight $c_{0,1} = 1$ and i.i.d. $\mathrm{Pareto}(1, 2)$ noise ($\alpha = 2$), forming a genuine `HTHSCM` with $\widetilde{F}_{0,1} = 1/\sqrt{2}$ and $\Gamma^*_{1,0} = \widetilde{F}_{0,1}^2 = 1/2$ ($\mathrm{an}(0) = \emptyset$), the unpowered recursion gives $1/2 - 0 = 1/2 \ne 1/\sqrt{2}$, whereas `(α, Γ*)` recovers `1/√2`.
- **Formalization resolution**: [`Identifiability.lean`](Papers/arxiv_2604_04118/Identifiability.lean) defines Algorithm 1 (`recoverStdAirFromCTC`) taking $(\alpha, \boldsymbol{\Gamma}^*)$ with the $\alpha$-powered update, proves exact recovery of $\widetilde{F}$ (`recoverStdAirFromCTC_stdCTCMatrix`), and records that the unpowered (`α = 1`) recursion recovers $\widetilde{F}_{ji}^\alpha$ (`recoverStdAirFromCTC_one_apply_stdCTCMatrix`).

### 4. Strict Positivity of Parent Edge Weights in Section 3.2 Examples 1–3

- **Source location**: Section 3.2, Examples 1–3 (`main.tex` lines 244, 271, and 298).
- **Note**: All three examples allow parent coefficients $c_{hi} \ge 0$, whereas Definition 1 Property 2 (`vanish_iff_zero`, line 167: $f_{\mathrm{pa}(i)}(x_{\mathrm{pa}(i)}, z) = 0 \iff (x_{\mathrm{pa}(i)}, z) = 0$) fails whenever $c_{hi} = 0$ for some $h \in \mathrm{pa}(i)$ (taking $x_h = 1$, $x_k = 0$ for $k \ne h$, and $z = 0$ gives $f_{\mathrm{pa}(i)}(x_{\mathrm{pa}(i)}, 0) = 0$). Equivalently, zero-weight edges must be omitted from the DAG edge set $E$, leaving strictly positive weights $c_{hi} > 0$ on $E$.
- **Counterexample** (`Papers.arxiv_2604_04118.counterexample_zero_weight_not_localStructuralFn`): When `c = 0` on a single-parent node (`Fin 1`), `IsLocalStructuralFn` fails for `linearLocalFn c`, `maxLinearLocalFn c`, and `lpLocalFn p c` (`p > 0`).
- **Formalization resolution**: [`Examples.lean`](Papers/arxiv_2604_04118/Examples.lean) and [`LpAndNonVacuity.lean`](Papers/arxiv_2604_04118/LpAndNonVacuity.lean) require `∀ u, 0 < c u` in `isLocalStructuralFn_{linear,maxLinear,lp}LocalFn` while proving the general AIR path formulas (`ancestralAgg_linear_single`, `ancestralAgg_maxLinear_single`, `ancestralAgg_lp_rpow_single`) for all non-negative edge weights $c_{uv} \ge 0$.

## Source & Attribution

- **Title**: *Heavy Tailed Homogeneous Structural Causal Models*
- **Author(s)**: Vishal Routh, Shuyang Bai
- **Copyright**: Copyright © 2026 Vishal Routh, Shuyang Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04118 (`arXiv:2604.04118v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Vishal Routh and Shuyang Bai, *Heavy Tailed Homogeneous Structural Causal Models* (`arXiv:2604.04118`), covering Sections 2–5 and the Supplementary Material under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- All declarations reside inside `namespace Papers.arxiv_2604_04118` across [`Papers/arxiv_2604_04118/`](Papers/arxiv_2604_04118/).
- Core mathematical objects are built directly on canonical shared carriers: finite directed acyclic graphs `Digraph V` with `Digraph.IsAcyclic` and `TauCeti.ArrowWalk`, regular variation `Asymptotics.IsRegularlyVarying`, cumulative distribution functions `ProbabilityTheory.cdf`, i.i.d. samples `ProbabilityTheory.IsIIDSample`, and Pareto laws `ProbabilityTheory.paretoMeasure`.
- Four minor mathematical discrepancies in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean).

## Module Map & Source Correspondence

| Module | Main declarations | Source correspondence (`main.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_04118/Defs.lean) | `pa`, `an`, `An`, `de`, `De`, `DirectedPath`, `IsRVPos`, `IsLocalStructuralFn`, `IsCoordMono`, `ancestralAgg`, `HTHSCM`, `HTHSCM.airMatrix`, `HTHSCM.stdAirMatrix`, `HTHSCM.stdCTC`, `HTHSCM.stdCTCMatrix` | Section 2, Definition 1, Eq. (6), Definition 3, Definition 4, Definition 5 |
| [`Examples.lean`](Papers/arxiv_2604_04118/Examples.lean) | `linearLocalFn`, `isLocalStructuralFn_linearLocalFn`, `ancestralAgg_linear_single`, `maxLinearLocalFn`, `isLocalStructuralFn_maxLinearLocalFn`, `ancestralAgg_maxLinear_single` | Section 3.2 Example 1 (Linear SCM, Eq. (7)) and Example 2 (Max-Linear Model) |
| [`LpAndNonVacuity.lean`](Papers/arxiv_2604_04118/LpAndNonVacuity.lean) | `lpLocalFn`, `isLocalStructuralFn_lpLocalFn`, `ancestralAgg_lp_rpow_single`, `ancestralAgg_lp_single_of_p_eq_one`, `ancestralAgg_lp_single_of_subsingleton_walk`, `exists_nondegenerate_HTHSCM` | Section 3.2 Example 3 ($\ell_p$ Model, Eq. (8)) and joint non-vacuity witness on i.i.d. Pareto noise |
| [`RegularVariationTail.lean`](Papers/arxiv_2604_04118/RegularVariationTail.lean) | `paretoTailMeasure`, `IsRVPos.tendsto_tail_Ioi_div`, `vagueTendsto_paretoTailMeasure_iff_isRVPos` | Supplementary Material Lemma 11 (univariate regular variation vague convergence) |
| [`MultivariateTail.lean`](Papers/arxiv_2604_04118/MultivariateTail.lean) | `iidAxisTailMeasure`, `vagueTendsto_iidAxisTailMeasure` | Supplementary Material Lemma 12 (i.i.d. product vague convergence onto coordinate axes) |
| [`HTHSCMTail.lean`](Papers/arxiv_2604_04118/HTHSCMTail.lean) | `HTHSCM.tendsto_tailRatio_eq_sum_airMatrix_rpow`, `HTHSCM.tendsto_maxTailRatio_eq_sum_airMatrix_rpow`, `HTHSCM.tendsto_excess_without_singleJump_div_eq_zero` | Supplementary Material Lemma 13 and Lemma 14 (single big jump asymptotics) |
| [`CausalTail.lean`](Papers/arxiv_2604_04118/CausalTail.lean) | `IsLocalStructuralFn.ge_mul_indicator`, `HTHSCM.stdCTC_eq_sum_stdAirMatrix_rpow`, `HTHSCM.stdCTC_eq_two_mul_origCTC_sub_one`, `HTHSCM.causal_cases_iff` | Remark 2 (Eq. (5)), Lemma 6, Theorem 7, and Table 1 |
| [`Identifiability.lean`](Papers/arxiv_2604_04118/Identifiability.lean) | `recoverStdAirFromCTC`, `recoverStdAirFromCTC_apply`, `HTHSCM.an_eq_setOf_stdCTC_eq_one`, `HTHSCM.card_anFinset_eq_sum_stdCTC`, `HTHSCM.recoverStdAirFromCTC_stdCTCMatrix`, `HTHSCM.recoverStdAirFromCTC_one_apply_stdCTCMatrix` | Section 5 Algorithm 1, Lemma 9, and Proposition 10 |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2604_04118/ErrataCounterexamples.lean) | `counterexample_deletionMono_not_preserved`, `counterexample_lp_air_ne_linear`, `counterexample_alg_unpowered_update`, `counterexample_zero_weight_not_localStructuralFn` | Compiling counterexamples for the four source discrepancies documented in `## Formalization Notes` |
