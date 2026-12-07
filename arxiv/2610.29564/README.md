# Inhomogeneous Random Graphs: How Heavy Tails Reshape Connectivity (`arXiv:2610.29564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Luisa Andreis, Luca Avena, Rajat Subhra Hazra, and Elena Matteini,
*Inhomogeneous random graphs: how heavy tails reshape connectivity* (`arXiv:2610.29564v1`), inside
`namespace Papers.arxiv_2610_29564` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Formal verification of Luisa Andreis, Luca Avena, Rajat Subhra Hazra, and Elena Matteini,
*Inhomogeneous random graphs: how heavy tails reshape connectivity* (`arXiv:2610.29564v1`),
identified three localized mathematical discrepancies in
`Arxiv_version_FINAL.tex`. Each discrepancy is repairable:
we formalize a counterexample (or strict lower bound falsifying the stated asymptotic) on the
paper's genuine carriers inside `namespace Papers.arxiv_2610_29564` under standard Lean
axioms, prove the sharp amended statement, and complete all downstream proofs unconditionally.

---

### 1. Missing $\varepsilon \le 1$ hypothesis in Lemma A.1 and Corollary A.3

- **Source location**: `Arxiv_version_FINAL.tex`, Lemma A.1
  (`\label{norma2}`, lines 2048–2054) and Corollary A.3 (`\label{probabilityofanedge}`,
  lines 2106–2115), `arXiv:2610.29564v1`.
- **Note**: While the conditional moment formulas for $\mathbb{E}_x[p_{12}^m]$ (Lemma A.1,
  lines 2040–2047) and $\mathbb{E}_x[p_{ij}]$ (Corollary A.2, lines 2095–2102) explicitly branch
  at $x \le 1/\varepsilon$ and take the value $1$ for $x > 1/\varepsilon$, the unconditional
  moment formulas for $\|p_{12}\|_m^m = \mathbb{E}[p_{12}^m]$ and $\bar{p} = \mathbb{E}[p_{12}]$
  integrate over $[1, 1/\varepsilon]$ and $[1/\varepsilon, \infty)$ without recording the standing
  condition $\varepsilon \le 1$ (notice Section A.1 opens with "fix $\eps > 0$ and $\alpha > 0$",
  line 2027). When $\varepsilon \ge 1$, every $x \ge 1$ satisfies $x \ge 1/\varepsilon$, so
  $\min(\varepsilon W_1 W_2, 1) = 1$ almost surely and therefore $\|p_{12}\|_m^m = \bar{p} = 1$.
- **Formal counterexample**: `Papers.arxiv_2610_29564.erratum_avgEdgeProb_gt_one_counterexample`
  in [`ExpectedDegree.lean`](Papers/arxiv_2610_29564/ExpectedDegree.lean) proves on `modelLaw 2 2 2` ($\alpha = 2$,
  $\varepsilon = 2 > 1$, $m = 1$) that:
  - `(modelLaw 2 2 2).real {ω : SampleSpace 2 | ω.2.Adj 0 1} = 1`,
  - `avgEdgeProb 2 2 = 1`, and
  - the unguarded Corollary A.3 expression evaluates to $8 \ln 2 - 4 > 1$, which cannot be a
    probability.
- **Formalization**: `Papers.arxiv_2610_29564.edgeProbMoment_eq` and
  `Papers.arxiv_2610_29564.avgEdgeProb_eq` (together with the split forms
  `edgeProbMoment_eq_of_le_one`, `edgeProbMoment_eq_one_of_one_le`, `avgEdgeProb_eq_of_le_one`,
  and `avgEdgeProb_eq_one_of_one_le`) in [`ExpectedDegree.lean`](Papers/arxiv_2610_29564/ExpectedDegree.lean) state the
  piecewise formula guarded by `if ε ≤ 1 then ... else 1` for all $\alpha, \varepsilon, m > 0$.
  All downstream asymptotics (`ε → 0⁺`) in Theorem 1 and Lemma 2.4 hold directly because
  $\varepsilon_n \le 1$ holds eventually.

---

### 2. Omitted logarithmic term in the $\alpha = 1$ summary asymptotic of $\phi_n$

- **Source location**: `Arxiv_version_FINAL.tex`, proof of Lemma 2.4
  (`\label{dust}`, line 1013) and caption of Table 1 (`\label{table:asymptotics_phi_detailed}`,
  line 2389), `arXiv:2610.29564v1`.
- **Note**: For $\alpha = 1$ and threshold $h(n) = 1 + (\ln n)^{-1}$, the summary display
  for the second-moment exponent $\phi_n$ states $\phi_n \simeq 2 \varepsilon_n n$, omitting the
  logarithmic term $-2 \varepsilon_n \ln(\varepsilon_n) n / \ln n$ recorded in the
  $\mathrm{Main}(\phi_n)$ row of Table 1 (lines 2359–2360). Under the subcritical hypothesis
  $\varepsilon_n n \to 0$ with $\varepsilon_n > 0$ (Lemma 2.4(1) at $\alpha = 1$), eventually
  $\varepsilon_n < 1/n$, so $-\ln(\varepsilon_n) / \ln n > 1$ and the omitted term dominates
  $2 \varepsilon_n n$ (rather than being $o(\varepsilon_n n)$).
- **Formal refutation of the truncated summary & adjusted formulation**:
  - `Papers.arxiv_2610_29564.dustPhi_eq_one_subcritical_lower_bound` in
    [`DustRegime.lean`](Papers/arxiv_2610_29564/DustRegime.lean) proves that whenever $\varepsilon_n > 0$ eventually and
    $\varepsilon_n n \to 0$, eventually $\frac{3}{2} (2 \varepsilon_n n) \le \phi_n$, which refutes
    $\phi_n / (2 \varepsilon_n n) \to 1$.
  - `Papers.arxiv_2610_29564.tendsto_dustPhi_div_of_eq_one` in
    [`DustRegime.lean`](Papers/arxiv_2610_29564/DustRegime.lean) establishes the sharp asymptotic ratio limit
    $\phi_n / \bigl(2 \varepsilon_n n - 2 \varepsilon_n \ln(\varepsilon_n) n / \ln n\bigr) \to 1$
    whenever $\varepsilon_n > 0$ eventually and $\varepsilon_n \to 0$.
  - Since $\varepsilon_n n \to 0$ still implies both $2 \varepsilon_n n \to 0$ and
    $-2 \varepsilon_n \ln(\varepsilon_n) n / \ln n \to 0$ (and hence $\phi_n \to 0$), the proof of
    Lemma 2.4 (`tendsto_isolatedCount_pos_of_rpow_mul_zero` in
    [`ConnectivityThreshold.lean`](Papers/arxiv_2610_29564/ConnectivityThreshold.lean)) and Theorem 2 remain valid.

---

### 3. Missing asymptotic qualifier in the first sentence of Lemma 6.4

- **Source location**: `Arxiv_version_FINAL.tex`, Lemma 6.4
  (`\label{hofinitoinomi}`, line 1911), `arXiv:2610.29564v1`.
- **Note**: The first sentence of Lemma 6.4 reads unconditionally: *"Let $u \in \mathbb{N}$.
  Then the $u$-th largest degree is realized by the vertex with the $u$-th largest weight."* On a
  fixed finite graph realization, however, Bernoulli edge sampling is independent across pairs, so
  the heaviest vertex $v_1$ can fail to achieve the maximum degree $\Delta_{(1)}$ with strictly
  positive probability. The proof in lines 1940–1985 itself proves the asymptotic statement
  $\mathbb{P}(D_n(v_u) = \Delta_{(u)} \;\forall u \in [k]) \to 1$ as $n \to \infty$ (line 1984).
- **Formal counterexample**:
  `Papers.arxiv_2610_29564.erratum_kthLargestDegree_not_always_kthLargestWeight` in
  [`ExtremeDegreeRankLaw.lean`](Papers/arxiv_2610_29564/ExtremeDegreeRankLaw.lean) constructs an explicit sample
  $(w_0, G_0) \in \mathrm{SampleSpace}\,3$ with weights $(3, 2, 1)$ (so $v_1 = 0$) and single
  edge $\{1, 2\}$ satisfying `kthLargestDegree 1 G₀ = 1 ≠ 0 = degreeRV 3 v₁ (w₀, G₀)`, and proves
  that the failure event `{ω : SampleSpace 3 | kthLargestDegree 1 ω.2 ≠ degreeRV 3 v₁ ω}` has
  strictly positive probability under `modelLaw 3 (1 / 2) (1 / 20)`.
- **Formalization**: `Papers.arxiv_2610_29564.tendsto_prob_forall_kthLargestDegree_eq_of_tendsto`
  and `Papers.arxiv_2610_29564.tendsto_prob_forall_kthLargestDegree_eq` in
  [`ExtremeDegreeRankLaw.lean`](Papers/arxiv_2610_29564/ExtremeDegreeRankLaw.lean) prove the high-probability rank
  preservation statement $\mathbb{P}(\forall u \in \{1, \dots, k\},\; \Delta_{(u)} = D_n(v_u)) \to 1$
  as $n \to \infty$, from which the joint limit law
  `tendstoInDistribution_kthLargestDegree_div_of_tendsto` and Theorem 6 / Remark 1.7 in
  [`ExtremeDegrees.lean`](Papers/arxiv_2610_29564/ExtremeDegrees.lean) follow cleanly.

## Source & Attribution

- **Title**: *Inhomogeneous random graphs: how heavy tails reshape connectivity*
- **Author(s)**: Luisa Andreis, Luca Avena, Rajat Subhra Hazra, Elena Matteini
- **Copyright**: Copyright © 2026 Luisa Andreis, Luca Avena, Rajat Subhra Hazra, Elena Matteini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29564 (`arXiv:2610.29564v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Figures

- **Completeness**: Every mathematical definition, construction, lemma, proposition,
  theorem, corollary, remark, table asymptotic, and inline TikZ diagram in the compiled TeX source
  (`Arxiv_version_FINAL.tex`) is proved in Lean 4 under **standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or open
  conjectures.
- **Figures and simulations**: Figures 1–2 (`\label{fig:simulazioninostre1}` and
  `\label{fig:simulazioninostre2}`, `Arxiv_version_FINAL.tex:488–500`) are empirical $n = 500$
  simulation plots (`alpha=0.3.pdf`, `2alpha=1.7.pdf`, `2alpha=10.pdf`, `ER2.pdf`); the two inline
  TikZ mathematical diagrams (`\label{fig:regimi_connettivita}`, lines 636–691, and
  `\label{fig:graph_structure}`, lines 1074–1108) capture the connectivity/diameter phase transitions
  and the hub-clique / neighborhood / isolated-set architecture proved in
  [`ConnectivityThreshold.lean`](Papers/arxiv_2610_29564/ConnectivityThreshold.lean) and
  [`GiantAndConnectivity.lean`](Papers/arxiv_2610_29564/GiantAndConnectivity.lean).
- **Source AI statement**: The authors note (`Arxiv_version_FINAL.tex:2402–2403`) LLM review of
  an initial draft that suggested the Hoeffding-based proof of Lemma 6.3.
- **Formalization notes**: Three localized discrepancies in `Arxiv_version_FINAL.tex` were identified,
  verified via formal counterexamples/lower bounds, and repaired with all downstream proofs intact
  (see [Formalization Notes](#formalization-notes)):
  1. Missing $\varepsilon \le 1$ guard in Lemma A.1 and Corollary A.3 (`erratum_avgEdgeProb_gt_one_counterexample`, `avgEdgeProb_eq`).
  2. Omitted $-2 \varepsilon_n \ln(\varepsilon_n) n / \ln n$ term in the $\alpha = 1$ summary asymptotic of $\phi_n$ in Lemma 2.4 and Table 1 caption (`dustPhi_eq_one_subcritical_lower_bound`, `tendsto_dustPhi_div_of_eq_one`).
  3. Missing "with high probability as $n \to \infty$" qualifier in the first sentence of Lemma 6.4 (`erratum_kthLargestDegree_not_always_kthLargestWeight`, `tendsto_prob_forall_kthLargestDegree_eq_of_tendsto`).

## Module Architecture

Root barrel: [`Papers/arxiv_2610_29564.lean`](Papers/arxiv_2610_29564/) (imports all 18 leaf
modules).

| Module | Topic & Paper Sections |
| --- | --- |
| [`Model.lean`](Papers/arxiv_2610_29564/Model.lean) | Pareto weight law, $\xi_\lambda$ & $\Gamma(-1, \lambda / (1 - \alpha))$, general kernel & $\mathbb{G}_n(\alpha, \varepsilon)$ (`modelLaw`, `graphLaw`), exchangeability, hubs $\mathcal{H}_\varepsilon$, $\mathcal{W}_\delta$, $\widebar{\mathcal{W}}_\delta$, component sizes, diameter guards, canonical $\varepsilon_n$ (Sec. 1.1, Sec. 1.2.2, App. A.3) |
| [`ExpectedDegree.lean`](Papers/arxiv_2610_29564/ExpectedDegree.lean) | Conditional & unconditional moments $\mathbb{E}_x[p_{12}^m]$, $\|p_{12}\|_m^m$, $\bar{p}$, Note 1 counterexample & repair, Theorem 1 expected degree, mixed-Poisson PGF limit, Lambert witness at $\alpha = 1$, scale-free tail (Sec. 1.2.1, App. A.1–A.2) |
| [`DustRegime.lean`](Papers/arxiv_2610_29564/DustRegime.lean) | Small vertices $\mathcal{S}_h$, isolated count $\mathcal{I}_h$, second-moment bound via $\phi_n$, Table 1 asymptotics across $\alpha \in (0, 1)$, $\alpha = 1$, $\alpha > 1$, Note 2 proof & repair (Sec. 2.2, App. A.3) |
| [`ConnectivityThreshold.lean`](Papers/arxiv_2610_29564/ConnectivityThreshold.lean) | Erdős–Rényi stochastic domination, supercritical connectivity (Lemma 2.1), hub diameter $\le 2$ bounds (Prop. 2.2, Cor. 2.3), dust regime (Lemma 2.4, Remark 2.5), Theorem 2 regimes & TikZ Fig. `\ref{fig:regimi_connettivita}` (Sec. 1.2.1, Sec. 2.1–2.3) |
| [`WeakHubsAndComponents.lean`](Papers/arxiv_2610_29564/WeakHubsAndComponents.lean) | Binomial law of $|\mathcal{W}_\delta|$, w.h.p. nonempty clique property of $\mathcal{W}_\delta$ (Lemma 3.4), isolation vs. $\widebar{\mathcal{W}}_\delta$ asymptotics (Lemma 3.5) (Sec. 3.1) |
| [`PointProcessLimit.lean`](Papers/arxiv_2610_29564/PointProcessLimit.lean) | LCSC spaces $(0, \infty]$ (`PosENNReal`) & $(0, 1]$ (`UnitIoc`), limiting Poisson point process $\Pi$ on $(0, \infty]$, functionals $\psi_w$, $F$, and $\Xi$ (Sec. 1.2.3, Sec. 3.2) |
| [`PointProcessApproximation.lean`](Papers/arxiv_2610_29564/PointProcessApproximation.lean) | Compactly supported truncations $f_w^{(\eta)}$, $\psi_w^{(\eta)}$, $F_\eta$ (Def. 3.8), vague continuity of $F_\eta$ (Lemma 3.9 part 1), $F_\eta(\Pi) \to F(\Pi)$ in $L^1$ & probability (Lemma 3.10) (Sec. 3.3) |
| [`PointProcessXi.lean`](Papers/arxiv_2610_29564/PointProcessXi.lean) | Laplace expectation of $\psi_w(\Pi)$, $\mathbb{E}[\Xi]$, zero-atom $\mathbb{P}(\Xi = 0) = 1 - e^{-\lambda}$, a.s. $\Xi < 1$, and non-degeneracy $\mathrm{Var}(\Xi) > 0$ (Sec. 1.2.2, Sec. 4) |
| [`EmpiricalPointProcess.lean`](Papers/arxiv_2610_29564/EmpiricalPointProcess.lean) | Empirical weak-hub point process $\Pi_n$ (Def. 3.1), vague convergence $\Pi_n \Rightarrow \Pi$ (Lemma 3.7), and $F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$ (Lemma 3.9 part 2) (Sec. 3.2–3.3) |
| [`GiantFunctionalConvergence.lean`](Papers/arxiv_2610_29564/GiantFunctionalConvergence.lean) | Uniform $L^1$/probability truncation bounds for $|F(\Pi_n) - F_\eta(\Pi_n)|$ (Lemma 3.11) and Billingsley theorem giving $F(\Pi_n) \xrightarrow{d} \Xi$ (Lemma 3.12) (Sec. 3.3) |
| [`PointProcessFunctionals.lean`](Papers/arxiv_2610_29564/PointProcessFunctionals.lean) | Degree profile $h(x)$ (Def. 1.6), vague pushforward $\mu[h]$, extreme atoms $Z_{(u)}$, vague continuity on simple infinite measures, Fréchet law of $Z_{(1)}$ & Remark 1.7 limit law properties (Sec. 1.2.3, Sec. 6) |
| [`DetachedComponents.lean`](Papers/arxiv_2610_29564/DetachedComponents.lean) | Expected $|\mathcal{I}|$ & $|\widebar{\mathcal{W}}_\delta|$, vanishing detached $k$-components $X_k = 0$ w.h.p. for $k > (1 - \alpha)^{-1}$, $\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}$ w.h.p., Corollary 3.6 (Sec. 3.1, Sec. 5.1) |
| [`GiantAndConnectivity.lean`](Papers/arxiv_2610_29564/GiantAndConnectivity.lean) | Conditional probabilities $\hat{p}_i(\mathbf{W})$ (Def. 3.13), concentration lemmas (Lemmas 3.14–3.16), Theorem 3 ($|\mathcal{C}_{\max}|/n \xrightarrow{d} 1 - \Xi$ & TikZ Fig. `\ref{fig:graph_structure}`), Theorem 4 ($\mathbb{P}(\text{connected}) \to 1 - e^{-\lambda}$) (Sec. 1.2.2, Sec. 3.4–3.5, Sec. 4) |
| [`SecondComponentAndDistance.lean`](Papers/arxiv_2610_29564/SecondComponentAndDistance.lean) | Theorem 5 ($\mathbb{P}(|\mathcal{C}_{(2)}| \ge k) \to 0$ for $k > (1-\alpha)^{-1}$), Prop. 1.4 Part 1 ($\mathrm{diam}(\mathcal{C}_{\max}) \le 2K + 3$ w.h.p.), Prop. 1.4 Part 2 ($\mathbb{P}(d(u,v) \le 3) \to 1$ under uniform pair kernels & joint `compProd` laws) (Sec. 1.2.2, Sec. 5) |
| [`BinomialShiftConcentration.lean`](Papers/arxiv_2610_29564/BinomialShiftConcentration.lean) | Exact Kearns–Saul / sub-Gaussian two-sided tail bound for $\mathrm{Bin}(m, p) / (m + 1)$ around $p$ supporting Lemma 6.3 denominator shift (Sec. 6) |
| [`DegreeOrderStatistics.lean`](Papers/arxiv_2610_29564/DegreeOrderStatistics.lean) | Degree point process $\Psi_n$ (Def. 1.5), weight/degree order statistics $W_{(u)}, v_u, \Delta_{(u)}$ (Defs. 6.1–6.2), Hoeffding uniform degree concentration around $h(\varepsilon_n W_i)$ (Lemma 6.3) (Sec. 1.2.3, Sec. 6) |
| [`ExtremeDegreeRankLaw.lean`](Papers/arxiv_2610_29564/ExtremeDegreeRankLaw.lean) | Note 3 finite-$n$ counterexample, almost-sure hub saturation, joint convergence of top rescaled weights, w.h.p. rank preservation $\Delta_{(u)} = D_n(v_u)$, joint top-$k$ degree limit law (Lemma 6.4) (Sec. 6) |
| [`ExtremeDegrees.lean`](Papers/arxiv_2610_29564/ExtremeDegrees.lean) | Theorem 6 vague convergence $\Psi_n \Rightarrow \Pi[h]$ and $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$, Remark 1.7 continuous CDF on $(0, 1)$ & saturation atom $1 - e^{-\lambda}$ at $1$ (Sec. 1.2.3, Sec. 6) |

## Claim-by-Claim Mapping to Source

All identifiers below live in `namespace Papers.arxiv_2610_29564`.

| Paper Item (`Arxiv_version_FINAL.tex`) | Lean Module | Primary Declarations |
| --- | --- | --- |
| Model $\mathbb{G}_n(\alpha, \varepsilon)$, Pareto($\alpha$), eqs. (1.1)–(1.3) (Sec. 1.1) | `Model` | `paretoLaw`, `edgeProbUnit`, `graphKernel`, `modelLaw`, `graphLaw`, `degreeRV`, `isolatedCount` |
| Def. 1.1 `\label{core}` (Core $\mathcal{H}_\varepsilon$) | `Model` | `coreHubs`, `mem_coreHubs_iff` |
| Def. 1.2 `\label{core_delta}` ($\delta$-Core $\mathcal{W}_\delta$) | `Model` | `weakHubs`, `mem_weakHubs_iff` |
| Def. 1.3 `\label{Ndelta}` ($\widebar{\mathcal{W}}_\delta$) | `Model` | `closedWeakHubs`, `mem_closedWeakHubs_iff`, `weakHubs_subset_closedWeakHubs` |
| Components, $\mathcal{C}_{(2)}$, $\mathcal{C}_{\max}$, diameter (L552–554) | `Model` | `componentsDesc`, `largestComponentFinset`, `largestComponentCard`, `secondLargestComponentCard`, `largestComponentSubgraph` |
| **Theorem 1** `\label{thm:expecteddegree}` & tail `\eqref{eq:mean_degree1}` | `ExpectedDegree` | `integral_degreeRV_modelLaw`, `tendsto_expected_degree_div`, `degreeMixingLaw`, `tendstoInDistribution_degree_mixedPoisson`, `exists_lambert_scaling`, `tendsto_mixedPoisson_tail_mul_rpow` |
| **Theorem 2** `\label{thm:dust and connectivity threshold}` | `ConnectivityThreshold` | `connectivity_regimes_le_one`, `connectivity_regimes_gt_one`, `connectivity_regimes`, `connectivity_regimes_graphLaw` |
| Inline TikZ Fig. `\label{fig:regimi_connettivita}` (L636–691) | `ConnectivityThreshold`, `ExpectedDegree` | Regime splits across $\alpha < 1$, $\alpha = 1$, $\alpha > 1$ in `connectivity_regimes` & `exists_lambert_scaling` |
| **Theorem 3** `\label{thm:giantsize}` & $\mathbb{E}[\Xi] = \xi_\lambda$ (L700–711) | `GiantAndConnectivity`, `PointProcessXi`, `Model` | `tendstoInDistribution_largestComponentCard_div_of_tendsto`, `tendstoInDistribution_largestComponentCard_div`, `tendstoInDistribution_largestComponentCard_div_graphLaw`, `integral_giantCompFunctional_pppLaw`, `integral_xiRV_eq_xiConst_upperIncompleteGamma`, `xiConst_eq_upperIncompleteGamma` |
| **Theorem 4** `\label{thm:nosharp}` | `GiantAndConnectivity` | `tendsto_connected_of_rpow_mul_tendsto`, `tendsto_connected_infinite_mean`, `tendsto_graphLaw_connected_infinite_mean` |
| **Theorem 5** `\label{thm:2nd_component}` & no-$k$-comp. comment | `SecondComponentAndDistance` | `tendsto_secondLargestComponentCard_ge_zero_of_tendsto`, `tendsto_secondLargestComponentCard_ge_zero`, `tendsto_graphLaw_secondLargestComponentCard_ge_zero`, `tendsto_exists_component_card_eq_zero_of_tendsto`, `tendsto_exists_component_card_eq_zero`, `tendsto_graphLaw_exists_component_card_eq_zero` |
| **Proposition 1.4** `\label{thm:extremeultrasmallworld}` | `SecondComponentAndDistance` | `tendsto_largestComponentSubgraph_ediam_le`, `tendsto_largestComponentSubgraph_diam_le`, `tendsto_graphLaw_largestComponentSubgraph_diam_le`, `tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero`, `tendsto_jointLargestPairLaw_edist_le_three`, `tendsto_jointLargestPairGraphLaw_edist_le_three`, `tendsto_jointLargestPairLaw_dist_le_three`, `tendsto_jointLargestPairGraphLaw_dist_le_three` |
| Def. 1.5 `\label{Psi_n}` ($\Psi_n$) | `DegreeOrderStatistics`, `PointProcessLimit` | `UnitIoc`, `degreeUnitIoc`, `empiricalDegreeMeasure` |
| Def. 1.6 `\label{h}` ($h$, $\mu[h]$) | `PointProcessFunctionals` | `degreeProfile`, `degreeProfileInv`, `integral_min_mul_paretoMeasure_eq_degreeProfile`, `degreeProfileMap`, `pushDegreeProfile`, `continuous_pushDegreeProfile` |
| **Theorem 6** `\label{thm:maxdegree}` | `ExtremeDegrees`, `PointProcessFunctionals` | `tendstoInDistribution_empiricalDegreeMeasure_of_tendsto`, `tendstoInDistribution_empiricalDegreeMeasure`, `tendstoInDistribution_empiricalDegreeMeasure_graphLaw`, `tendstoInDistribution_maxDegree_div_of_tendsto`, `tendstoInDistribution_maxDegree_div`, `tendstoInDistribution_maxDegree_div_graphLaw`, `hasLaw_kthLargestAtom_one` |
| **Remark 1.7** `\label{oss:max_degree}` | `PointProcessFunctionals`, `ExtremeDegrees` | `measureReal_kthLargestAtom_one_le`, `measureReal_degreeProfile_kthLargestAtom_one_le`, `measureReal_degreeProfile_kthLargestAtom_one_eq_one`, `tendsto_prob_maxDegree_div_le_of_tendsto`, `tendsto_prob_maxDegree_div_le`, `tendsto_prob_maxDegree_div_pred_eq_one_of_tendsto`, `tendsto_prob_maxDegree_div_pred_eq_one` |
| Lemma 2.1 `\label{connectivity1}` | `ConnectivityThreshold` | `inhomogeneousRandomMeasure_real_mono_of_le_of_isUpperSet`, `binomialRandom_real_le_inhomogeneousRandomMeasure_of_isUpperSet`, `tendsto_connected_of_mul_div_log_atTop`, `tendsto_graphLaw_connected_of_mul_div_log_atTop` |
| Proposition 2.2 `\label{core_bounds}` | `ConnectivityThreshold` | `coreHubs_nonempty_le_ediam_le_connected`, `coreHubs_nonempty_le_diam_le_two_le_connected` |
| Corollary 2.3 `\label{conalpha}` | `ConnectivityThreshold` | `tendsto_coreHubs_nonempty_of_rpow_mul_atTop`, `tendsto_ediam_le_two_of_rpow_mul_atTop`, `tendsto_diam_le_two_of_rpow_mul_atTop`, `tendsto_connected_of_rpow_mul_atTop` |
| Lemma 2.4 `\label{dust}` & Remark 2.5 `\label{obs2}` | `ConnectivityThreshold`, `DustRegime` | `tendsto_isolatedCount_pos_of_rpow_mul_zero`, `tendsto_isolatedCount_pos_of_mul_div_log_zero`, `tendsto_not_connected_of_subcritical`, `dustPhi_eq_one_subcritical_lower_bound`, `tendsto_dustPhi_div_of_eq_one` |
| Inline TikZ Fig. `\label{fig:graph_structure}` (L1074–1108) | `WeakHubsAndComponents`, `DetachedComponents`, `PointProcessXi`, `GiantAndConnectivity` | Hub clique $\mathcal{W}_\delta$, neighborhood $\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}$, complementary isolation fraction $\mathbb{E}[\Xi] = \xi_\lambda$, and non-degeneracy $\mathrm{Var}(\Xi) > 0$ |
| Def. 3.1 `\label{defofPin}` ($\Pi_n$) | `EmpiricalPointProcess` | `weakHubsWeight`, `empiricalHubSubsetMeasure`, `empiricalHubWeightMeasure`, `empiricalHubMeasure` |
| Def. 3.2 `\label{def:PPP_limit}` ($\Pi$) | `PointProcessLimit` | `PosENNReal`, `pppIntensity`, `PPPSpace`, `pppLaw` |
| Def. 3.3 `\label{psieF}` ($\psi_w$, $F$) | `PointProcessLimit` | `logIntegrand`, `psiFunctional`, `giantCompFunctional`, `xiRV`, `ae_psiFunctional_eq_tprod_pppLaw` |
| Lemma 3.4 `\label{coredeltaexists}` | `WeakHubsAndComponents` | `hasLaw_card_weakHubs`, `tendsto_card_weakHubs_le_zero`, `tendsto_weakHubs_nonempty_isClique_of_tendsto`, `tendsto_weakHubs_nonempty_isClique` |
| Lemma 3.5 `\label{isolatedornot}` | `WeakHubsAndComponents` | `tendsto_vertexZero_eq_zero_of_tendsto`, `tendsto_zero_mem_closedWeakHubs_of_tendsto`, `tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto` |
| Corollary 3.6 `\label{isolatedornot2}` | `DetachedComponents` | `tendsto_closedWeakHubs_subset_largestComponentFinset`, `tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto`, `tendsto_expected_largestComponentCard_div_of_tendsto` |
| Lemma 3.7 `\label{PPPCOLORLLARY}` ($\Pi_n \Rightarrow \Pi$) | `EmpiricalPointProcess` | `tendstoInDistribution_empiricalHubMeasure_of_tendsto`, `tendstoInDistribution_empiricalHubMeasure` |
| Def. 3.8 `\label{def_approx}` ($f_w^{(\eta)}, \psi_w^{(\eta)}, F_\eta$) | `PointProcessApproximation` | `truncLogReal`, `truncLogTest`, `psiApprox`, `giantCompApprox` |
| Lemma 3.9 `\label{B0}` ($F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$) | `PointProcessApproximation`, `EmpiricalPointProcess` | `continuous_giantCompApprox`, `tendstoInDistribution_giantCompApprox_of_tendsto`, `tendstoInDistribution_giantCompApprox` |
| Lemma 3.10 `\label{B1}` ($F_\eta(\Pi) \xrightarrow{\mathbb{P}} F(\Pi)$) | `PointProcessApproximation` | `tendsto_l1_giantCompApprox`, `tendsto_prob_giantCompApprox` |
| Lemma 3.11 `\label{B2}` ($F(\Pi_n) - F_\eta(\Pi_n)$ bound) | `GiantFunctionalConvergence` | `eventually_prob_giantComp_sub_approx_lt_of_tendsto`, `tendsto_limsup_prob_giantComp_sub_approx_of_tendsto` |
| Lemma 3.12 `\label{continuitàdiF}` ($F(\Pi_n) \xrightarrow{d} \Xi$) | `GiantFunctionalConvergence` | `tendstoInDistribution_of_approx`, `tendstoInDistribution_giantCompFunctional_of_tendsto`, `tendstoInDistribution_giantCompFunctional` |
| Def. 3.13 `\label{hatp}` ($\hat{p}_i(\mathbf{W})$) | `GiantAndConnectivity` | `condNotWeakHubNeighProb`, `condNotWeakHubNeighProb_eq_psiFunctional` |
| Lemma 3.14 `\label{lemmaA}` | `GiantAndConnectivity` | `tendsto_prob_abs_compl_closedWeakHubs_sub_avg_ge` |
| Lemma 3.15 `\label{lemmaB}` | `GiantAndConnectivity` | `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge_of_tendsto`, `tendsto_prob_abs_avg_condNotWeakHubNeighProb_sub_giantComp_ge` |
| Lemma 3.16 `\label{lemmaginatsize}` | `GiantAndConnectivity` | `tendstoInDistribution_compl_closedWeakHubs_div_of_tendsto`, `tendstoInDistribution_card_closedWeakHubs_div_of_tendsto` |
| Section 4 non-degeneracy of $\Xi$ (`\mathbb{P}(\Xi = 0) = 1 - e^{-\lambda}`, $\Xi < 1$, $\mathrm{Var}(\Xi) > 0$) | `PointProcessXi` | `ae_giantCompFunctional_eq_zero_iff`, `measureReal_giantCompFunctional_eq_zero`, `ae_giantCompFunctional_lt_one`, `variance_giantCompFunctional_pos` |
| Section 5.1 eq. `\eqref{X_K}` ($X_k = 0$ w.h.p.) | `DetachedComponents` | `detachedConnectedSetCount`, `tendsto_expected_detachedConnectedSetCount_zero_of_tendsto`, `tendsto_detachedConnectedSetCount_eq_zero_of_tendsto` |
| Defs. 6.1–6.2 ($W_{(u)}$, $v_u$, $\Delta_{(u)}$) | `DegreeOrderStatistics` | `kthLargestWeight`, `kthLargestWeightVertex`, `kthLargestDegree`, `kthLargestWeight_eq_kthLargestAtom` |
| Lemma 6.3 `\label{lem:uniform_concentration}` | `DegreeOrderStatistics` | `binomial_real_abs_div_sub_gt_le_exp_hoeffding`, `tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto` |
| Lemma 6.4 `\label{hofinitoinomi}` & Note 3 | `ExtremeDegreeRankLaw` | `erratum_kthLargestDegree_not_always_kthLargestWeight`, `tendsto_prob_forall_kthLargestDegree_eq_of_tendsto`, `tendstoInDistribution_kthLargestDegree_div_of_tendsto` |
| Lemma A.1 `\label{norma2}`, Cor. A.2 `\label{expectedprobgivenaweight}`, Cor. A.3 `\label{probabilityofanedge}` & Note 1 | `ExpectedDegree` | `condEdgeProbMoment_eq`, `edgeProbMoment_eq`, `condEdgeProbMoment_one_eq`, `avgEdgeProb_eq`, `erratum_avgEdgeProb_gt_one_counterexample` |
| Def. A.4 `\label{S}`, Prop. A.5 `\label{smallverticesmoments3}`, Lemma A.6 `\label{smallverticesmoment2}` | `DustRegime`, `Model` | `generalGraphKernel`, `generalModelLaw`, `smallVertices`, `isolatedSmallCount`, `dustPhi`, `exists_second_moment_ratio_isolatedSmallCount_le`, `tendsto_isolatedSmallCount_pos_of_dustPhi` |
| Table 1 `\label{table:asymptotics_phi_detailed}` & Note 2 | `DustRegime` | `tendsto_dustPhi_div_of_lt_one`, `tendsto_dustPhi_div_of_eq_one`, `dustPhi_eq_one_subcritical_lower_bound`, `tendsto_dustPhi_div_of_one_lt` |

## Verification

On the frozen commit `HEAD`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_29564'
lake exe axioms --module 'Papers.arxiv_2610_29564'
```
