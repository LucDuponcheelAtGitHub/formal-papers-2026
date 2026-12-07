# Transformer-Based Flow Shop Scheduling Using MILP-Generated Training Data (`arXiv:2608.29690v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, combinatorial decision-space cardinalities, constrained autoregressive decoding guarantees, parallel-slot discrete-event simulation (DES) rendering, decoder-only Transformer architecture and sampling dynamics, amortized runtime break-even analysis, and mixed-integer linear programming (MILP) formulation in Roderich Wallrath, *Transformer-Based Flow Shop Scheduling Using MILP-Generated Training Data* (`arXiv:2608.29690v1`).

## Formalization Notes

Notes on minor typographic slips, overloaded symbols, and domain guards encountered while formalizing `main.tex` (`arXiv:2608.29690v1`):

1. **Unselected-job completion collapse index in Equation `\eqref{eq:collapse}` (Appendix B, line 500)**:
   - *Source statement*: Equation `\eqref{eq:collapse}` is written $C_{jm} \leq H s_j \;\forall j, k$, using $m$ instead of the quantified machine index $k$.
   - *Formalization*: Formalized consistently for every job $j \in \mathcal{P}$ and machine $k \in \mathcal{M}$ as `v.C j k ≤ H * v.s j` in `IsFlowShopMILPCore.collapse` ([`MILPFormulation.lean`](Papers/arxiv_2608_29690/MILPFormulation.lean)).

2. **Machine-index and horizon boundary conditions in Equations `\eqref{eq:flow}` and `\eqref{eq:makespan}` (Appendix B, lines 499 and 507)**:
   - *Source statement*: Equation `\eqref{eq:flow}` writes $C_{j1} \geq p_{j1} s_j$ and $C_{jk} \geq C_{j,k-1} + p_{jk} - H(1 - s_j) \;\forall j,\; k \geq 2$, and Equation `\eqref{eq:makespan}` writes $C_{\max} \geq C_{jM} \;\forall j$, implicitly assuming $M \ge 1$ and a valid scheduling horizon $H \ge C_{\max} + \max_{j,k} p_{jk}$.
   - *Formalization*: Explicit positivity guards `0 < M` and `k + 1 < M` are included in `IsFlowShopMILPCore.flow_zero`, `IsFlowShopMILPCore.flow_succ`, and `IsFlowShopMILPCore.makespan`, and the exact big-M horizon sufficiency `Cmax + p j k ≤ H` is made explicit in `exists_isFlowShopMILPFeasible_of_validSchedule` ([`MILPFormulation.lean`](Papers/arxiv_2608_29690/MILPFormulation.lean)).

3. **Offline wall-clock rounding and MILP break-even instance count (`6500` vs. `6800`, Section 4.3 line 415 vs. Section 5 line 454)**:
   - *Source statement*: Section 4.3 (`Amortized runtime analysis`, line 415) states that generating $K = 40000$ schedules at 30 minutes on 2 threads per solve requires $40000$ CPU-hours ($\approx 26$ days on 64 cores), training adds $3$ days, and transformer inference saves $\approx 386\,\mathrm{s}$ per instance against MILP, amortizing after approximately $6500$ instances (and after $\approx 18000$ instances against IG at $138\,\mathrm{s}$ saving). Section 5 (`Conclusion`, line 454) states that the offline investment amortizes after $6800$ uses compared to the MILP model.
   - *Formalization*: Both offline wall-clock conventions are formalized explicitly in [`PrefixAndRuntime.lean`](Papers/arxiv_2608_29690/PrefixAndRuntime.lean):
     - Unrounded 64-core offline cost: $(40000 \cdot 3600)/64 + 3 \cdot 86400 = 2{,}509{,}200\,\mathrm{s}$, yielding continuous break-even $2{,}509{,}200 / 386 \in (6500, 6501)$ (`Nat.ceil = 6501`, `breakEven_unrounded_milp_bounds`) and $2{,}509{,}200 / 138 \in (18182, 18183)$ (`Nat.ceil = 18183`, `breakEven_unrounded_ig_bounds`).
     - Rounded integer-day offline cost: $(26 + 3) \cdot 86400 = 2{,}505{,}600\,\mathrm{s}$, yielding continuous break-even $2{,}505{,}600 / 386 \in (6491, 6492)$ (`Nat.ceil = 6492`, `breakEven_roundedDays_milp_bounds`) and $2{,}505{,}600 / 138 \in (18156, 18157)$ (`Nat.ceil = 18157`, `breakEven_roundedDays_ig_bounds`).
     - `study_milp_amortization_regimes` verifies that $n = 6800$ strictly amortizes the offline cost under both conventions whereas $n = 6490$ has not yet broken even.

4. **Overloaded symbol $T$ for sequence length and sampling temperature (Section 3.1 line 210 vs. Section 3.2 line 228)**:
   - *Source statement*: Section 3.1 uses $T = N \cdot M$ for the token sequence length, while Section 3.2 (`Sampling-based search`) also denotes the softmax temperature parameter by $T$.
   - *Formalization*: Sequence length is typed as `T : ℕ` (`TransformerArchitecture.lean`) and sampling temperature as `τ : ℝ` (`TrainingAndDecoding.lean`).

5. **Constrained-decoding feasibility hypotheses and layer-normalization variance guard (Section 3.2 line 225, Section 4.1 line 247, Appendix A line 473)**:
   - *Source statement*: Section 3.2 states that constrained decoding emits a valid schedule of length $T = N \cdot M$ (implicitly assuming $N \le N_{\mathrm{pool}}$, $M \ge 1$, and $W_j \neq \emptyset$ for each pool job $j$); Section 4.1 line 247 writes $t_p \in 1,\dots,16$ without braces around the set; and Appendix A line 473 specifies layer normalization without writing the numerical stability constant $\varepsilon > 0$.
   - *Formalization*: `feasibleMask_nonempty_of_lt` and `exists_validFullExtension` ([`ConstrainedDecodingAndDES.lean`](Papers/arxiv_2608_29690/ConstrainedDecodingAndDES.lean)) explicitly assume `0 < M`, `N ≤ N_pool`, and `∀ j, (elig j).Nonempty`; `layerNorm` ([`TransformerArchitecture.lean`](Papers/arxiv_2608_29690/TransformerArchitecture.lean)) explicitly includes `ε : ℝ` (`0 < ε`).

## Source & Attribution

- **Title**: *Transformer-Based Flow Shop Scheduling Using MILP-Generated Training Data*
- **Author(s)**: Roderich Wallrath
- **Copyright**: Copyright © 2026 Roderich Wallrath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29690 (`arXiv:2608.29690v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions and theorems live inside `namespace Papers.arxiv_2608_29690` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes every mathematical definition, combinatorial count, lower bound, decoding invariant, DES/parallel-slot capacity equivalence, Transformer padding-invariance and simplex property, cross-entropy/temperature/nucleus sampling identity, amortized break-even characterization, and MILP soundness/cut-validity/completeness theorem in `main.tex` (`arXiv:2608.29690v1`).
- Empirical benchmark experiments (Gurobi solver wall-clock runs, neural network training curves, and numerical comparisons across 50 random seeds in Section 4.3 and Appendix C) are computational evaluations rather than mathematical theorems; the analytical formulas and concrete benchmark parameter instantiations (`N = 8, M = 4, N_pool = 20, |W| = 3, |V| = 152, B = 1600`, and the 3-job 3-machine worker-wait example) are verified symbolically.

## Module Structure

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_29690.lean`](Papers/arxiv_2608_29690/) | All | Root umbrella re-exporting all six formalization modules |
| [`DecisionSpaceComplexity.lean`](Papers/arxiv_2608_29690/DecisionSpaceComplexity.lean) | §3.1, §4, §4.2 | Pool operation-token vocabulary (`\|V\| = 152`), remaining sequencing space $S_{\mathrm{seq}}$, joint selection–sequencing space $S_{\mathrm{total}}$, and exact benchmark cardinalities |
| [`PrefixAndRuntime.lean`](Papers/arxiv_2608_29690/PrefixAndRuntime.lean) | §3.2, §4.1–§4.3, §5 | Valid/job-capped prefix spaces, first-machine lower bound $S_{\mathrm{prefix}} \ge \frac{N_{\mathrm{pool}}!}{(N_{\mathrm{pool}}-t_p)!}\|W\|^{t_p}$, GA budget ($1600$), and cumulative runtime break-even characterizations |
| [`ConstrainedDecodingAndDES.lean`](Papers/arxiv_2608_29690/ConstrainedDecodingAndDES.lean) | §3.1–§3.2, §4, §4.1 | Training prefix–target pairs, constrained decoding state machine, schedule validity by construction, deadlock-free completion, parallel-slot FIFO DES rendering, `Scheduling.RespectsCapacity` equivalence, and the 3-job 3-machine worker-wait witness |
| [`TransformerArchitecture.lean`](Papers/arxiv_2608_29690/TransformerArchitecture.lean) | §3.1, §4, App. A | Token embeddings, relative-bias masked multi-head self-attention, GELU FFN, layer normalization, stacked `L`-layer Transformer, end-to-end padding invariance, and study hyperparameter witness |
| [`TrainingAndDecoding.lean`](Papers/arxiv_2608_29690/TrainingAndDecoding.lean) | §3.2, §4 | Next-token cross-entropy loss, temperature-scaled masked softmax, nucleus (`top-p`) filtering, unmodified `(T, p) = (1, 1)` recovery, and best-of-$K_s$ makespan search |
| [`MILPFormulation.lean`](Papers/arxiv_2608_29690/MILPFormulation.lean) | §3.1, §4.1, App. B | Flow shop MILP formulation (`\eqref{eq:selection}`–`\eqref{eq:cuts}`), prefix fixing and fencing, MILP soundness, strengthening cut validity, big-M completeness, and non-vacuity witness |
