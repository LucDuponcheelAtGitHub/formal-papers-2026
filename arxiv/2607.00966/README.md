# Dynamic Averaging on Regular Graphs (`arXiv:2607.00966`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dean Kraizberg's paper *Dynamic Averaging on Regular Graphs* (`arXiv:2607.00966`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Two-Vertex Complete Graph ($n = 2$, $G = K_2$) in the Logarithmic Lower Bound

- **Source location**: `mainReg.tex`, Section 2, Theorem (`\label{thm:main-lower}`, lines 283–291) and proof in Section 4.2 (`\label{sec:BoundsRegGraphs}`, lines 1310–1317).
- **Statement in source**:
  > Let $G = (V, E)$ be a finite connected $d$-regular graph with $|V| = n$. For every $\delta > 0$, there exists a constant $c_\delta > 0$ such that for every deterministic sequence $0 < \delta \le w_t \le 1$,
  > $$\sup_{t \ge 0} \mathbb{E}[\mathrm{Gap}(t)] \ge c_\delta \log n.$$
- **Note**: Every hypothesis of the theorem holds for the complete graph $G = K_2$ on $n = 2$ vertices ($d = 1$, $|E| = 1$) with unit arrivals $w_t \equiv 1$ ($\delta = 1$). Because $K_2$ has only a single edge $\{0, 1\}$, every step $t \ge 0$ averages both coordinates to the exact same value $x_0(t+1) = x_1(t+1) = (x_0(t) + x_1(t) + w_t)/2$. Consequently, $\mathrm{Gap}(t) = 0$ identically for all $t \ge 0$, so
  $$\sup_{t \ge 0} \mathbb{E}[\mathrm{Gap}(t)] = 0 < c_\delta \log 2$$
  for every $c_\delta > 0$. (In the coupon-collector proof at lines 1310–1317, picking $t_n = \Theta(n \log n) \ge 1$ leaves zero untouched vertices when $n = 2$ because the single edge touches both vertices at step $t = 0$.)
- **Formalization**:
  - `Papers.arxiv_2607_00966.not_regular_expected_gap_lower_fin_two` (`Papers/arxiv_2607_00966/MainResults.lean`) constructs the explicit counterexample on `G = (⊤ : SimpleGraph (Fin 2))` with `w _ = 1`, proving that `G` is connected and `1`-regular while `⨆ t, E[Gap(t)] = 0 < c * Real.log 2` for every `c > 0`.
  - `Papers.arxiv_2607_00966.regular_expected_gap_lower` (`Papers/arxiv_2607_00966/MainResults.lean`) establishes the sharp corrected statement under the additional hypothesis `Fintype.card V ≠ 2` (covering the trivial `n = 1` case where `log 1 = 0` as well as all `n ≥ 3`, where connectivity and `d`-regularity force `d ≥ 2`).

## Source & Attribution

- **Title**: *Dynamic Averaging on Regular Graphs*
- **Author(s)**: Dean Kraizberg
- **Copyright**: Copyright © 2026 Dean Kraizberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00966 (`arXiv:2607.00966v3`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Let $G = (V, E)$ be a finite connected $d$-regular simple graph on $n = |V|$ vertices, and let $(w_t)_{t \ge 0}$ be a deterministic arrival sequence with $0 \le w_t \le 1$. Starting from $x(0) = 0$, at each step $t \ge 0$ a uniformly random edge $e = \{u, v\} \in E$ is chosen and the loads at $u$ and $v$ are replaced by $(x_u(t) + x_v(t) + w_t)/2$. Writing $X_i(t) = x_i(t) - \frac{1}{n}\sum_{s < t} w_s$ for the centered load vector and $\mathrm{Gap}(t) = \max_i X_i(t) - \min_i X_i(t)$ for the discrepancy:

1. **Pairwise mixed-tail concentration**: $\mathbb{P}(|X_v(t) - X_u(t)| \ge x) \le 2 \exp\!\bigl(-c \min\bigl\{\frac{x^2}{d R_{\mathrm{eff}}(u, v) + \Re_G + 2},\, \frac{x}{\Re_G + 1}\bigr\}\bigr)$ uniformly in $t \ge 0$ and $(w_t)$, where $\Re_G = d \max_{\{u, v\} \in E} R_{\mathrm{eff}}(u, v)$.
2. **Generic-chaining discrepancy bound**: $\mathbb{E}[\mathrm{Gap}(t)] \le C\bigl(\gamma_2(V, \rho) + (\Re_G + 1)\log(2n)\bigr)$ for the resistance metric $\rho(u, v) = \sqrt{d R_{\mathrm{eff}}(u, v)}$, and $\mathbb{E}[\mathrm{Gap}(t)] \le C\bigl(\sqrt{d R_{\max}(G)\log(2n)} + (\Re_G + 1)\log(2n)\bigr)$.
3. **Applications**:
   - **Cycle $C_n$ ($n \ge 3$)**: $\mathbb{E}[\mathrm{Gap}(t)] \le C\sqrt{n}$ for $0 \le w_t \le 1$, and $\mathbb{E}[\mathrm{Gap}(t)] \ge c_\delta \sqrt{n}$ for $0 < \delta \le w_t \le 1$ and $t \ge n^3$, resolving the conjecture of Alistarh, Nadiradze, and Sabour.
   - **2D discrete torus $\mathbb{T}_m^2 = C_m \mathbin{\square} C_m$ ($n = m^2$)**: $\mathbb{E}[\mathrm{Gap}(t)] \le C \log(m^2)$ for $m \ge 1$ and $0 \le w_t \le 1$.
   - **Arbitrary finite connected $d$-regular graphs**: $\mathbb{E}[\mathrm{Gap}(t)] \le C_d \sqrt{n}$ for $0 \le w_t \le 1$, and $\sup_{t \ge 0} \mathbb{E}[\mathrm{Gap}(t)] \ge c_\delta \log n$ for $0 < \delta \le w_t \le 1$ whenever $n \ne 2$ (see `## Formalization Notes` for the degenerate $n = 2$, $G = K_2$ case where $\mathrm{Gap}(t) \equiv 0$).

All numbered theorems, propositions, lemmas, corollaries, and remarks in Sections 2–4 of `mainReg.tex` are formalized unconditionally under standard Lean axioms. Section 5 (*Further Discussion*) records open research directions and unnumbered heuristics and is outside the theorem inventory.

## Module Structure

- `Papers/arxiv_2607_00966.lean`: Root umbrella module re-exporting all paper modules.
- `Papers/arxiv_2607_00966/Model.lean`: Resistance parameters (`rMax`, `reParam`, `resistanceMetric`), edge-averaging operators (`averagingMatrix`, `edgeMidVec`, `edgeCenteredVec`), product-measure probability space (`uniformEdgeMeasure`, `processMeasure`), load processes (`loadVec`, `centeredLoadVec`, `gap`), Remark 2.1 (`reParam_le_deg`, `reParam_eq_of_isEdgeTransitive`), and Lemma 3.1 (`mgf_succ`).
- `Papers/arxiv_2607_00966/MGFFoundation.lean`: Quadratic energy potential `rQuad`, Lemma 3.4 (`voltage_oscillation_bound`), Proposition 3.5 (`one_step_mgf_bound`), and Proposition 3.2 (`mgf_bound`).
- `Papers/arxiv_2607_00966/TailTools.lean`: Elementary exponential and logarithmic bounds, Lemma 3.3 (`mixed_generic_chaining`), fourth-moment tail integration (`fourth_moment_le_of_mixed_tail`), and Paley–Zygmund support lower bound (`prob_ge_one_ge_sq_integral_div_integral_sq`).
- `Papers/arxiv_2607_00966/TailAndGap.lean`: Theorem 2.2 (`pairwise_tail_bound_one_twelfth`, `pairwise_tail_bound`) and Theorem 2.3 (`expected_gap_bound`, `bddAbove_expected_gap`).
- `Papers/arxiv_2607_00966/TorusSpectrum.lean`: Cycle edge-transitivity and $\gamma_2$ resistance bound (`gamma2_sqrt_effectiveResistance_cycleGraph_le`), 2D discrete torus `torusGraph m`, and Fourier spectral $O(\log(m^2))$ resistance bound (`torus_effectiveResistance_le`).
- `Papers/arxiv_2607_00966/CycleSecondMoment.lean`: Cyclic shift invariance, arrival-monotonicity comparison, and discrete Lyapunov energy lower bound (`exists_pair_cycleGraph_second_moment_ge`).
- `Papers/arxiv_2607_00966/MainResults.lean`: Corollary 2.4 (`cycle_expected_gap_upper`), Corollary 2.5 (`torus_expected_gap_upper`), Theorem 2.6 (`regular_expected_gap_upper`), Theorem 2.7 (`regular_expected_gap_lower` and `K_2` counterexample `not_regular_expected_gap_lower_fin_two`), and Theorem 2.8 (`cycle_expected_gap_lower`).
