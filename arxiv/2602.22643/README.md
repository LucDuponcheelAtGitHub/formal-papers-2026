# Topological Entropy, Mean Dimension, and Weakly Equivalent Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`). All definitions, theorems, lemmas, and examples are packaged strictly inside `namespace Papers.arxiv_2602_22643` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical dynamical systems, topological entropy, mean dimension, and dimension-theory carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record statement discrepancies found while formalizing Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), together with compiling Lean counterexamples on canonical carriers and amended statements proved under standard Lean axioms.

### 1. Strict vs. non-strict inequality in the spanning-partition sandwich (Section 3.2, Lemma 3.1)

- **Source location**: `Topological_entropy,_mean_dimension,_and_weakly_equivalent_flows.tex`, lines 150, 159, and 163–165 (Section 3.2, Lemma 3.1).
- **Note**: In Section 3.1, $\mathrm{span}_\varepsilon(X, d)$ is defined as the minimum cardinality of a set $A \subseteq X$ satisfying the *strict* condition $\forall x \in X, \exists a \in A, d(a, x) < \varepsilon$. In Section 3.2, $\mathrm{part}_\varepsilon(X, d)$ is defined as the minimum cardinality of a target set $B$ admitting a map $f : X \to B$ satisfying the *non-strict* condition $f(x) = f(x') \implies d(x, x') \le \varepsilon$. Because of the strict vs. non-strict boundary, the lower inequality in Lemma 3.1,
  $$\mathrm{span}_\varepsilon(X, d) \le \mathrm{part}_\varepsilon(X, d),$$
  fails at boundary scales where distinct points achieve exact distance $\varepsilon$.
- **Counterexample (`PartitionEntropy.lean`)**: Theorem `Papers.arxiv_2602_22643.exists_compact_partEps_lt_spanEps` exhibits the compact discrete metric space `Bool` with the $0$–$1$ indicator metric `d x y = if x = y then 0 else 1` at $\varepsilon = 1$: the constant map `fun _ : Bool ↦ ()` is a $1$-partition giving `partEps d 1 = 1`, whereas no single element strictly $1$-spans `Bool`, giving `spanEps d 1 = 2` and `¬ (spanEps d 1 ≤ partEps d 1)`.
- **Amended statement (`PartitionEntropy.lean`)**: Theorem `Papers.arxiv_2602_22643.spanEps_gt_le_partEps_and_partEps_le_spanEps_half` proves the sharp sandwich valid for all $0 < \varepsilon < \varepsilon'$:
  $$\mathrm{span}_{\varepsilon'}(X, d) \le \mathrm{part}_\varepsilon(X, d) \le \mathrm{span}_{\varepsilon / 2}(X, d),$$
  which suffices to establish equality of the $\varepsilon \to 0^+$ topological entropy limits in `topEntropyHomeo_eq_sSup_spanScaleEntropy` and `toEReal_topEntropyHomeo_eq_coverEntropy`.

### 2. Missing absolute value $|N|$ in the flow-iterate scale-entropy lemma (Section 3.4)

- **Source location**: `Topological_entropy,_mean_dimension,_and_weakly_equivalent_flows.tex`, lines 220–223 (Section 3.4, unlabelled lemma on $\phi^N$).
- **Note**: Section 3.4 defines $\phi^N = (\phi_{N t})_{t \in \mathbb{R}}$ for every $N \in \mathbb{R}$ and states both $\mathrm{h}_{\mathsf{top}}(X, \phi^N) = N \cdot \mathrm{h}_{\mathsf{top}}(X, \phi)$ and the intermediate-horizon scale-entropy identity
  $$\lim_{r \to +\infty} \frac{\log \mathrm{part}_\varepsilon(X, d^{\phi^N}_{[0, r]})}{r} = N \cdot \lim_{r \to +\infty} \frac{\log \mathrm{part}_\varepsilon(X, d^\phi_{[0, r]})}{r}$$
  for every $N \in \mathbb{R}$, omitting the absolute value $|N|$. Since $\mathrm{part}_\varepsilon \ge 1$ for nonempty compact $X$, the left-hand side is always $\ge 0$, whereas the right-hand side is strictly negative whenever $N < 0$ and the scale entropy of $\phi$ is positive.
- **Counterexample (`FlowPartitionEntropy.lean`)**: Theorem `Papers.arxiv_2602_22643.exists_flow_neg_iterate_scaleEntropy_ne` constructs the unit suspension flow `ϕ = (Dynamics.twoSidedShift Bool).suspensionFlow` on `(Dynamics.twoSidedShift Bool).SuspensionSpace` (a compact metrizable space on which `ϕ` has no fixed points, satisfying all standing assumptions of the paper) and its time-reversal `ϕ_neg = ϕ.reverse` ($N = -1$), showing `0 < topEntropyFlow ϕ` and exhibiting a compatible metric `d` and scale `ε > 0` with `0 < flowPartScaleEntropy ϕ_neg d ε` and `flowPartScaleEntropy ϕ_neg d ε ≠ (-1 : ℝ) * flowPartScaleEntropy ϕ d ε`.
- **Amended statement (`FlowPartitionEntropy.lean`)**: Theorems `Papers.arxiv_2602_22643.flowPartScaleEntropy_rescaled_eq` and `Papers.arxiv_2602_22643.topEntropyFlow_rescaled_eq` prove the sharp scaling laws for all $N \in \mathbb{R}$:
  $$\mathrm{flowPartScaleEntropy}(\phi_N, d, \varepsilon) = |N| \cdot \mathrm{flowPartScaleEntropy}(\phi, d, \varepsilon), \qquad \mathrm{topEntropyFlow}(\phi_N) = |N| \cdot \mathrm{topEntropyFlow}(\phi).$$

## Source & Attribution

- **Title**: *Topological entropy, mean dimension, and weakly equivalent flows*
- **Author(s)**: Lei Jin, Yixiao Qiao
- **Copyright**: Copyright © 2026 Lei Jin, Yixiao Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22643 (`arXiv:2602.22643`, version `arXiv:2602.22643v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical constructions and results of `arXiv:2602.22643v1` (Sections 2 through 6), including time-reparameterization cocycles for weakly equivalent flows without fixed points, the partition-based reformulation of topological entropy for homeomorphisms and continuous flows, review and cube evaluation of mean dimension, Ohno's topological entropy relation and its mean-dimension analogue for fixed-point-free flows, and the explicit compactified special-flow / countable-bouquet example with fixed points having infinite mean dimension and zero topological entropy.
- **Formalization notes**: Two boundary discrepancies in `arXiv:2602.22643v1` (the strict-vs-nonstrict comparison between $\mathrm{span}_\varepsilon$ and $\mathrm{part}_\varepsilon$ in Section 3.2, Lemma 3.1, and the missing absolute value $|N|$ in the flow-iterate scale-entropy lemma of Section 3.4) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2602.22643.lean`](Papers/arxiv_2602_22643/) — top-level umbrella re-exporting all 15 modules.
- [`TimeReparameterization.lean`](Papers/arxiv_2602_22643/TimeReparameterization.lean) — Section 2 weak equivalence (`AreWeaklyEquivalent`), absence of fixed points (`HasNoFixedPoints`), rescaled flows (`rescaledFlow`), canonical time-reparameterization cocycle `timeReparam` ($\theta$), continuity, ergodic average bounds (Lemma 2.1), equicontinuity (Lemmas 4.2 and 4.4), level-crossing times (`levelCrossingTime`, Lemma 4.5), and inverse cocycle $\tau$.
- [`WidthDimension.lean`](Papers/arxiv_2602_22643/WidthDimension.lean) — Section 3.5 non-strict $\varepsilon$-width dimension `widimEps`, sandwich equivalence with `Dynamics.widimWith`, polyhedral attainment, convergence to `coveringDim`, product subadditivity, and the Lebesgue cube lemma on $[0, 1]^n$.
- [`PartitionEntropy.lean`](Papers/arxiv_2602_22643/PartitionEntropy.lean) — Sections 3.1–3.2 spanning-set and partition quantities `spanEps` and `partEps`, repaired Lemma 3.1 sandwich + `Bool` boundary counterexample, partition submultiplicativity (Lemma 3.2), Fekete convergence, metric independence, and equivalence with `Dynamics.coverEntropy`.
- [`FactorShiftEntropy.lean`](Papers/arxiv_2602_22643/FactorShiftEntropy.lean) — Section 3.3 factor monotonicity of `topEntropyHomeo`, compatible dyadic shift metric `dyadicShiftDist`, topological entropy $\log 2$ of the full two-shift `Dynamics.twoSidedShift Bool`, and discrete $\ell^\infty$-cube partition cardinalities.
- [`FlowPartitionEntropy.lean`](Papers/arxiv_2602_22643/FlowPartitionEntropy.lean) — Section 3.4 continuous-time Bowen metrics `flowBowenDist`/`flowBowenDistIcc`, flow partition entropy `topEntropyFlow`, time-$1$ homeomorphism bridge, repaired $|N|$-scaling law for rescaled flows $\phi_{Nt}$, and $N = -1$ suspension counterexample.
- [`FlowMeanDimension.lean`](Papers/arxiv_2602_22643/FlowMeanDimension.lean) — Section 3.5 discrete and flow mean dimension (`meanDimHomeo`, `flowMeanDim`), Fekete convergence, metric independence, bridge to `Dynamics.meanDim`, time-$1$ bridge, $|N|$-scaling, and embedding monotonicity.
- [`MeanDimensionNoFixedPoints.lean`](Papers/arxiv_2602_22643/MeanDimensionNoFixedPoints.lean) — Section 4 Lemma 4.3, Lemma 4.6, Theorem 4.1 (`m \cdot \mathrm{mdim}(Y, \psi) \le \mathrm{mdim}(X, \varphi) \le M \cdot \mathrm{mdim}(Y, \psi)` and proportionality corollary), plus a non-vacuity witness on `AddCircle (1 : ℝ)`.
- [`CountingBounds.lean`](Papers/arxiv_2602_22643/CountingBounds.lean) — Section 5.1 monotone integer tuple set `countingSet L n N`, binomial cardinality bounds, and Lemma 5.2 iterated limit.
- [`EntropyNoFixedPoints.lean`](Papers/arxiv_2602_22643/EntropyNoFixedPoints.lean) — Sections 5.2–5.3 unit-cocycle factor $(S, \sigma)$ and graph factor $(H, \varphi \times \sigma)$, Lemma 5.3, Theorem 5.1 (`m \cdot h_{\mathrm{top}}(Y, \psi) \le h_{\mathrm{top}}(X, \varphi) \le M \cdot h_{\mathrm{top}}(Y, \psi)` and proportionality corollary), plus a non-vacuity witness on `AddCircle (1 : ℝ)`.
- [`FixedPointExampleBase.lean`](Papers/arxiv_2602_22643/FixedPointExampleBase.lean) — Section 6.1a compact alphabet $I = [0, 1] \cup \{-1\}$, inductive words $H_n, \tilde{H}_n$, coordinate pattern `letterAt`, $[0, 1]$-counts, and uniform $(-1)$-run bounds.
- [`FixedPointSubshift.lean`](Papers/arxiv_2602_22643/FixedPointSubshift.lean) — Sections 6.1b and 6.2 two-sided string $E$, base subshift $(B, \sigma)$ (`BaseSubshift`), fixed-point uniqueness $\{-1\}^\mathbb{Z}$, and $\mathrm{mdim}(B, \sigma) \ge 1/4$.
- [`FixedPointSuspension.lean`](Papers/arxiv_2602_22643/FixedPointSuspension.lean) — Section 6.1c punctured base $A_\star$, cylinders `cylQ`, special-flow suspension `PuncturedSuspension`, one-point compactification `CompactifiedSuspension`, metrizability, and weak equivalence across positively lower-bounded continuous roofs.
- [`FixedPointExampleRoof.lean`](Papers/arxiv_2602_22643/FixedPointExampleRoof.lean) — Sections 6.2–6.3 constant unit roof `roofOne`, `(ExampleSpaceY, exampleFlowY)` with `1 / 4 ≤ flowMeanDim exampleFlowY`, unbounded roof `roofZero`, `(ExampleSpaceX, exampleFlowX)`, weak equivalence, and spanning candidate sets `spanningG` and `spanningV`.
- [`FixedPointExampleEntropy.lean`](Papers/arxiv_2602_22643/FixedPointExampleEntropy.lean) — Section 6.3 $(2\varepsilon)$-spanning verification for $\{\infty\} \cup G \cup V$ and vanishing entropy `topEntropyFlow exampleFlowX = 0`.
- [`FixedPointExampleMain.lean`](Papers/arxiv_2602_22643/FixedPointExampleMain.lean) — Section 6 countable bouquet compactification (`CountableBouquet`, `countableBouquetFlow`), weak equivalence preservation, amplification of positive mean dimension to `⊤`, preservation of zero entropy, reduced example, and Theorem 6.1.

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2602.22643v1`) | Key Lean Declarations (`Papers.arxiv_2602_22643`) |
|:--- |:--- |
| Sec. 2 (cocycle $\theta$, continuity) | `timeReparam`, `psi_timeReparam`, `timeReparam_add`, `continuous_timeReparam` |
| Sec. 2, Lemma 2.1 | `reparamMin_le_timeReparam_div_le_reparamMax`, `reparamMin_pos`, `reparamMax_pos` |
| Sec. 3.1–3.2 (Lemmas 3.1, 3.2) | `spanEps`, `partEps`, `spanEps_gt_le_partEps_and_partEps_le_spanEps_half`, `exists_compact_partEps_lt_spanEps`, `partEps_dynDist_add_le`, `topEntropyHomeo`, `toEReal_topEntropyHomeo_eq_coverEntropy` |
| Sec. 3.3 (factors & full shift) | `topEntropyHomeo_le_of_semiconj_surjective`, `topEntropyHomeo_twoSidedShift_bool`, `log_partEps_pi_discrete_of_one_le` |
| Sec. 3.4 (flow entropy & iterates) | `topEntropyFlow`, `topEntropyFlow_eq_topEntropyHomeo_one`, `flowPartScaleEntropy_rescaled_eq`, `topEntropyFlow_rescaled_eq`, `exists_flow_neg_iterate_scaleEntropy_ne` |
| Sec. 3.5 (mean dimension & Lebesgue lemma) | `widimEps`, `widimEps_unitCube`, `meanDimHomeo`, `flowMeanDim`, `flowMeanDim_eq_dynamics_meanDim_one` |
| Sec. 4, Lemmas 4.2, 4.4, 4.5 | `exists_pos_forall_flow_dist_lt`, `exists_pos_forall_abs_timeReparam_sub_lt`, `levelCrossingTime`, `continuous_levelCrossingTime` |
| Sec. 4, Lemmas 4.3, 4.6 & Theorem 4.1 | `widimEps_dynDist_one_le_flowBowenDistIcc_add`, `widimEps_dynDist_reparamMin_succ_le_flowBowenDistIcc_add`, `flowMeanDim_weaklyEquivalent_bounds`, `exists_pos_flowMeanDim_eq_mul_of_areWeaklyEquivalent` |
| Sec. 5.1, Lemma 5.2 | `countingSet`, `card_countingSet_le`, `card_countingSet_ge`, `tendsto_log_card_countingSet_div_atTop`, `tendsto_inv_mul_countingSet_limit_atTop` |
| Sec. 5.2–5.3, Lemma 5.3 & Theorem 5.1 | `ReparamGraphH`, `reparamGraphFlow`, `log_partEps_psi_le_reparamGraphFlow_add_log_countingSet`, `topEntropyFlow_weaklyEquivalent_bounds`, `exists_pos_topEntropyFlow_eq_mul_of_areWeaklyEquivalent` |
| Sec. 6.1–6.2 (construction & $\mathrm{mdim}(Y, \psi) > 0$) | `BaseSubshift`, `quarter_le_meanDim_baseShift`, `CompactifiedSuspension`, `areWeaklyEquivalent_exampleFlowX_exampleFlowY`, `quarter_le_flowMeanDim_exampleFlowY`, `pos_flowMeanDim_exampleFlowY` |
| Sec. 6.3 ($\mathrm{h}_{\mathsf{top}}(X, \phi) = 0$) | `roofZero`, `spanningG`, `spanningV`, `exists_params_isSpanningSet_exampleFlowX`, `topEntropyHomeo_exampleFlowX_one_eq_zero`, `topEntropyFlow_exampleFlowX_eq_zero` |
| Sec. 6, Reduced Statement & Theorem 6.1 | `CountableBouquet`, `countableBouquetFlow`, `exists_weaklyEquivalent_flows_pos_meanDim_zero_entropy`, `exists_weaklyEquivalent_flows_infinite_meanDim_zero_entropy` |
