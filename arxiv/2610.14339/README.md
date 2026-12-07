# Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, convex relaxations, single-level reformulations, and exactness analysis from:

> Novel Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik,
> *A Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations and Single-level Reformulations*,
> `arXiv:2610.14339` (publication date `2026-10-09`), https://arxiv.org/abs/2610.14339.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in the compiled LaTeX source `root.tex` (`arXiv:2610.14339`, publication date `2026-10-09`), together with their Lean 4 repairs and compiling counterexamples on non-degenerate gas pipeline networks.

---

### 1. Omitted Slack-Node Multiplier Condition in eMDP (`\eqref{eq:emdp_certificate}` vs. Theorem `\ref{thm:exactness}`(i)–(ii))

- **Source location**: `root.tex`, Eq. `\eqref{eq:emdp_certificate}` (lines 421–429) and Theorem `\ref{thm:exactness}`(i)–(ii) (lines 450–462).
- **Note**: In Eq. `\eqref{eq:equality_map}` (lines 307–312), the equality constraint vector `H(x, y)` has `|ℕ| + 1` components (`A f - B_g g + B_d d` indexed by `ℕ`, plus the slack-node squared-pressure constraint `\Pi_s - K = 0`), with matching multiplier vector `v \in \mathbb{R}^{|\mathbb{N}|+1}` (line 358). However, the printed eMDP definition in Eq. `\eqref{eq:emdp_certificate}` (lines 426–427) imposes
  $$v_i H_i(x, z) = 0, \qquad i \in \mathbb{N},$$
  omitting the `(|\mathbb{N}| + 1)`-th slack-pressure product `v_s (\Pi_s^z - K) = 0`. Without that condition, `v^{\mathsf T} H(x, z)` can be strictly negative at a stationary point `z`, breaking the implication `eMDP -> MDP` used in the proof of Theorem `\ref{thm:exactness}`(i)–(ii) (lines 467 and 473).
- **Counterexample (`Papers/arxiv_2610_14339/SingleLevelEquivalence.lean`)**: `erratum1GasNetwork` and `erratum1_printed_emdp_unsound`. On a two-node network (`0 ->c 1` compressor, `1 ->p 0` pipe, strictly positive resistance, capacities, and pressure lower bounds `1 \le \Pi_n \le 4`, slack node `0` with `K = 1`, surrogate weight `\beta_c = 1`), at `x = (0, 0)` the point `y = (f_p = 1, f_c = 1, \Pi_0 = 1, \Pi_1 = 2)` is feasible (and satisfies exact Weymouth equality) with `Q(y) = 1`, while `y_0 = (0, 0, 1, 1)` gives `\varphi(x) = Q(y_0) = 0`. Taking `z = (0, 0, 0, 1)`, `u_{\mathrm{pressMin}, 1} = 1` (all other `u = 0`), `v_{\mathrm{nodal}} = 0`, and `v_{\mathrm{slack}} = 1` yields a constant-zero Lagrangian `L(x, \cdot, u, v) \equiv 0` (so `\nabla_z L = 0`), `Q(y) - Q(z) = 0 \le 0`, `u_\ell G_\ell(z) = 0 \ge 0`, and `v_i H_i(x, z) = 0` for all `i \in \mathbb{N}`, satisfying the literal printed predicate `GasMarketNetwork.IsPrintedEMDPFeasibleEps` at `\varepsilon = 0` while `y \notin \mathbb{S}_{\mathrm{rel}}(x)` and `Q(y) - \varphi(x) = 1 > 0`.
- **Formalization**: Quantify the equality product condition over all `|ℕ| + 1` components `GasEqIdx N := N ⊕ Unit` (`∀ i : GasEqIdx N, v i * net.gasEqCon x i z = 0`), implemented in `GasMarketNetwork.IsGasEMDPFeasibleEps`, under which Theorem `\ref{thm:exactness}`(i)–(ii) hold (`gas_five_formulations_proj_eq_certifiableSet`, `gas_three_term_suboptimality_of_emdpEps`).

---

### 2. Unconditioned Strong-Duality Biconditional when Follower Feasibility Fails (`Theorem \ref{thm:exactness}`(i))

- **Source location**: `root.tex`, Theorem `\ref{thm:exactness}`(i), final biconditional (line 454), and proof (line 471).
- **Note**: Line 454 states that the common `(x, y)`-projection of the five single-level reformulations equals the feasible set of Eq. `\eqref{eq:bilevel_rel}` if and only if `\mathbb{X}_{\mathrm{D}} = \mathbb{X}`, and line 471 justifies this equivalence by stating that `\mathbb{S}_{\mathrm{rel}}(x)` is nonempty for every `x \in \mathbb{X}`. However, the paper places no blanket follower-feasibility hypothesis on `\mathbb{X}`, and explicitly remarks earlier (lines 252 and 369) that upper-feasible allocations `x \in \mathbb{X}` can fail to admit a follower-feasible state under fixed pipe directions and capacity bounds. When `x_0 \in \mathbb{X}` has empty follower feasible set, `\varphi(x_0) = +\infty` so `x_0 \notin \mathbb{X}_{\mathrm{D}}`, yet `(x_0, y)` belongs to neither set in Eq. `\eqref{eq:bilevel_rel}`.
- **Counterexample (`Papers/arxiv_2610_14339/SingleLevelEquivalence.lean`)**: `erratum2GasNetwork` and `erratum2_projection_eq_bilevel_while_strongDual_ne_upper` (and planar witness `Optimization.Bilevel.exists_empty_response_certifiable_eq_bilevel_fin2` in `PaperLib/Optimization/Bilevel/DualReformulation.lean`). On the two-node gas network `erratum2GasNetwork` (`0 ->c 1` and `0 ->p 1` with capacities `1`, producer/consumer upper bounds `4`, slack pressure `K = 4`, pressure bounds `[1, 4]`), every `x \in \mathbb{X}` with `\mathbb{S}_{\mathrm{rel}}(x) \neq \emptyset` attains zero surrogate cost with zero duality gap, so the certifiable set and all five single-level projections equal the full relaxed bilevel feasible set; nevertheless `x' = (3, 3) \in \mathbb{X}` exceeds the total network capacity `1 + 1 = 2` and is follower-infeasible, making `\mathbb{X}_{\mathrm{D}} \neq \mathbb{X}`.
- **Formalization**: State the unconditional characterization (`gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff`) that equality holds iff `x \in \mathbb{X}_{\mathrm{D}}` for every `x \in \mathbb{X}` with `\mathbb{S}_{\mathrm{rel}}(x)` nonempty, and isolate the `\mathbb{X}_{\mathrm{D}} = \mathbb{X}` equivalence under the explicit nonemptiness hypothesis `∀ x ∈ net.upperFeasibleSet, (net.relaxedFollowerResponse x).Nonempty` (`gas_certifiableSet_eq_bilevelRelaxedFeasibleSet_iff_strongDualSet`, realized on `threeNodeCompleteStrongDualNet`).

## Source & Attribution

- **Title**: *A Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations and Single-level Reformulations*
- **Authors**: Novel Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik
- **Copyright**: Copyright © 2026 the authors (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2610.14339 (`arXiv:2610.14339v1`, publication date `2026-10-09`; formalized from the staged LaTeX source `root.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code URL https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (comprising `Papers/arxiv_2610_14339.lean`, `Papers/arxiv_2610_14339/*.lean`, and `README.md`, together with the reusable convex parametric bilevel dual-reformulation theory in `PaperLib/Optimization/Bilevel/DualReformulation.lean`) is an AI-generated work adapted from the source preprint, translating the mathematical definitions, network models, formulations, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2610_14339` and `PaperLib.Optimization.Bilevel.DualReformulation` compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - **Section 2 (`\ref{sec:bilevel}`)**: upper-level market equilibrium model (`\Phi_u`, supply/demand box limits, global clearing), lower-level exact OGF constraints (nodal incidence conservation `A f = B_g g - B_d d`, exact signed-quadratic Weymouth law `signedSq`, bilinear compressor boost, slack pressure, adiabatic compressor work), and the exact bilevel problem (`GasNetwork.lean`).
  - **Section 3 (`\ref{sec:relax}`)**: linear compressor pressure-rise surrogate `\tilde\Phi_l`, exact elimination of compressor ratios `\alpha_c` for `\Pi_i > 0` (plus zero-pressure sharpness), fixed-direction pipe restriction `Y_{fd}(x) \subseteq Y_{ex}(x)` with bidirectional strictness witness, exact convex hull of the forward-flow Weymouth graph, rotated second-order cone representation (`ProperCone.rotatedSecondOrderCone`), and `ParamProgram` instantiation with verified convexity, `C^\infty` smoothness, and continuous affinity (`ConvexRelaxation.lean`).
  - **Section 4 (`\ref{sec:reform}`)**: general convex parametric single-level dual reformulations (`PaperLib.Optimization.Bilevel.DualReformulation`) and their gradient-based specialization to relaxed gas networks: projection equivalence of exact MPCC, WDP, MDP, repaired eMDP, and LDR onto the certifiable response set; certified three-term suboptimality decomposition for `\varepsilon`-relaxed formulations; duality-gap lifting thresholds `\tau(x)`; active strong-duality witnesses on three-node networks; and compiling counterexamples for two statement discrepancies (`SingleLevelEquivalence.lean`).
  - **Section 5 (`\ref{sec:numer}`)**: Table 1 consumer parameters, `3` MPa squared pressure normalization, exact Gurobi signed-Weymouth reformulation, Scholtes complementarity relaxation, closedness and convexity of the operating regions, variational characterization of the Euclidean projected stationarity residual `R_S`, and relative comparison metrics (`NumericalInstance.lean`).
- **Outside formal scope**: Empirical Python 3.12 / Ipopt 3.14.19 / Gurobi 12.0.2 solver executions, timings, and numerical output tables (Tables 2–3 in Section 5), as well as the six-node network topology and resistance values provided only in external PDF figures omitted from `root.tex`.

## Source-to-Module Map

| Source section (`root.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section `\ref{sec:bilevel}` (Eqs. 1–12) | [`GasNetwork.lean`](Papers/arxiv_2610_14339/GasNetwork.lean) | `GasMarketNetwork`, `nodalBalance_implies_marketBalance`, `upperObj`, `IsExactNetworkFeasible`, `IsBilevelExactFeasible`, `threeNodeGasNetwork_feasible` |
| Section `\ref{sec:relax}` (Eqs. 13–24, Fig. 1) | [`ConvexRelaxation.lean`](Papers/arxiv_2610_14339/ConvexRelaxation.lean) | `surrLowerObj`, `exists_compRatio_iff_affine`, `fixedDirFlowPressureSet_subset_exactFlowPressureSet`, `convexHull_forwardWeymouthGraph_eq`, `mem_rotatedSecondOrderCone_weymouth_iff`, `relaxedGasProgram`, `convexOn_gasIneqCon`, `contDiff_gasIneqCon`, `affine_gasEqCon` |
| Section `\ref{sec:reform}` (general theory) | [`DualReformulation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Bilevel/DualReformulation.lean) | `ParamProgram`, `mpccProj_eq_certifiableSet`–`ldrProj_eq_certifiableSet`, `three_term_suboptimality_of_isWDPFeasibleEps`, `ldr_lift_at_dualityGap_iff`, `wdp_lift_at_dualityGap_iff_of_strongConvexOn`, planar gap witnesses |
| Section `\ref{sec:reform}` (Theorem `\ref{thm:exactness}`) | [`SingleLevelEquivalence.lean`](Papers/arxiv_2610_14339/SingleLevelEquivalence.lean) | `IsGasMPCCFeasible`–`IsGasLDRFeasibleEps`, `gas_five_formulations_proj_eq_certifiableSet`, `gas_three_term_suboptimality_of_*`, `gas_ldr_lift_*`, `gas_wdp_lift_*`, `threeNodeGasNetwork_strongDual_witness`, `threeNodeCompleteStrongDualNet_exact_eq`, `erratum1_printed_emdp_unsound`, `erratum2_projection_eq_bilevel_while_strongDual_ne_upper` |
| Section `\ref{sec:numer}` (Table 1, §§5.1–5.2 metrics) | [`NumericalInstance.lean`](Papers/arxiv_2610_14339/NumericalInstance.lean) | `sixNodeConsNode`, `sixNodeDemandCap`, `sixNodeBidPrice`, `normalizedSqPress`, `exists_nonneg_sq_eq_mul_iff_signedSq`, `IsScholtesFeasible`, `operatingRegion`, `projStationarityResidual_eq_zero_iff`, `relDiffPercent`, `residualExcess` |
| Paper umbrella | [`arxiv-2610.14339.lean`](Papers/arxiv_2610_14339/) | Public re-export of all four paper modules |

## Verification

```bash
lake build --no-ansi -q PaperLib.Optimization.Bilevel 'Papers.arxiv_2610_14339'
lake exe runLinter --no-build PaperLib.Optimization.Bilevel 'Papers.arxiv_2610_14339'
lake exe axioms --module 'Papers.arxiv_2610_14339'
```
