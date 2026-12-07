# Concurrent Coded Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zijian Zhang and Yuan Shen, *Concurrent Coded Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks* (`arXiv:2609.33753v1`, `CC_SMNR_v8.tex`).

## Formalization Scope

- **Mathematical Coverage (Sections II–V & Analytical Benchmarks)**:
  - **Section II (`Defs.lean`, `ProtocolAndEstimation.lean`)**: Pairwise Euclidean range $d_{n_1,n_2} = \lVert \mathbf{p}_{n_1} - \mathbf{p}_{n_2} \rVert$ on `EuclideanSpace ℝ (Fin 2)`, time of flight $\operatorname{ToF}(n_1,n_2) = d_{n_1,n_2} / c$, affine local clock skew $k^{(n)} = 1 + e^{(n)}$ and timestamp model $\gamma_\alpha^{(n)} = k^{(n)} t_\alpha^{(n)} + \theta^{(n)} + w_\alpha^{(n)}$, and clock-offset cancellation in timestamp intervals $D_{\mu,\nu}^{(n)}$.
  - **Section III (`Defs.lean`, `ProtocolAndEstimation.lean`)**: Three-stage CC-SM-NR protocol ($R + 2$ rounds with initial and final reference broadcasts), binary transmit--listen codewords and supports, directional observation count $\Gamma_{n_1 \to n_2}(\mathbf{X})$, bidirectional feasibility, global optimality and uniqueness of the uniform ML synchronization interval estimator $\widehat{\mathsf{T}} = (\max_n \mathsf{T}^{(n)}) / (1 + e_{\max})$, full-network coverage including reference node $1$, noiseless ToF/range recovery and mismatch error bounds, convex-combination range estimation, and the Table I ($N = 10, R = 5$) and Figure 2(b) ($N = 7, R = 4$) schedules.
  - **Section IV-A (`UnconstrainedRounds.lean`)**: Antichain characterization of bidirectional feasibility (`Lemma 1`), Sperner-optimal unconstrained minimum round count $R_\infty^\star = \min\{R : \binom{R}{\lfloor R/2 \rfloor} \ge N - 1\}$ (`Theorem 1`), central-binomial $\Theta(2^R / \sqrt{R})$ and logarithmic asymptotic scaling law $R_\infty^\star = \log_2(N - 1) + \frac{1}{2}\log_2\log_2(N - 1) + \mathcal{O}(1)$ (`Corollary 1`), and Table II round counts.
  - **Section IV-B & Appendix A (`ConstrainedRounds.lean`)**: Concurrency-constrained minimum-round formulation (`Problem (19)`), universal lower bound $\lceil M q / K_{\max} \rceil \le R$ and $(q = 1, K_{\max} = 1)$ / $(q = 1, K_{\max} \ge M)$ boundary reductions, load-balancing exchange potential reduction (`Appendix A`) and almost-regular constant-weight existence (`Lemma 2`), necessary and sufficient constant-weight feasibility (`Theorem 2`), minimum constant-weight round count $R_{\mathrm{cw}}^\star$, and complete constant-weight layer load formula (`Corollary 2`).
  - **Section V (`ScheduleDesign.lean`, `RedundantScheduleDesign.lean`, `ComplexityAndPartialConn.lean`)**: Symmetry reduction and smallest candidate weight $w_R$, search initialization at $R_\infty^\star$, load-balancing exchange loop, and exact optimality of `Algorithm 1` for $q = 1$; Hamming-distance and intersection characterizations for $q > 1$, admissible candidate set $\mathcal{C}(\mathcal{F})$, greedy selection (`Algorithm 2`), deterministic disjoint-block fallback ($R = M q, w = q$), adaptive schedule extension (`Algorithm 3`) with $R_{\mathrm{cw,LB}} \le R_{\mathrm{alg}} \le M q$, sequential $q$-redundant SM-NR baseline ($M q + 2$ rounds), operation-count bounds and the $\mathcal{O}(M^2 w)$ exchange-step bound, partial-connectivity feasibility and round-count monotonicity on `SimpleGraph (Fin M)`, and Table III benchmarks.
- **Empirical Simulation Plots (Section VI)**: Section VI's Monte Carlo RMSE and SMACOF localization simulation curves (`Figs. 3–11`) are empirical numerical experiments; its analytical cycle-cost expressions (`eq:sim_costs`, `eq:sim_smnr_q`) are formalized in `Defs.lean` and `RedundantScheduleDesign.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2609.33753.lean`](Papers/arxiv_2609_33753/) | Root umbrella re-exporting all modules |
| [`Papers/arxiv-2609.33753/Defs.lean`](Papers/arxiv_2609_33753/Defs.lean) | Core definitions: range, ToF, clocks, codewords, schedules, feasibility predicates, $R_\infty^\star$, $R_{\mathrm{cw}}^\star$ |
| [`Papers/arxiv-2609.33753/ProtocolAndEstimation.lean`](Papers/arxiv_2609_33753/ProtocolAndEstimation.lean) | Offset cancellation, uniform ML sync interval estimator, reference coverage, ToF/range estimators, Table I |
| [`Papers/arxiv-2609.33753/UnconstrainedRounds.lean`](Papers/arxiv_2609_33753/UnconstrainedRounds.lean) | Lemma 1 (antichain), Theorem 1 (Sperner bound), Corollary 1 (asymptotic scaling), Table II |
| [`Papers/arxiv-2609.33753/ConstrainedRounds.lean`](Papers/arxiv_2609_33753/ConstrainedRounds.lean) | Problem (19) bounds/cases, Appendix A exchange, Lemma 2, Theorem 2, $R_{\mathrm{cw}}^\star$, Corollary 2 |
| [`Papers/arxiv-2609.33753/ScheduleDesign.lean`](Papers/arxiv_2609_33753/ScheduleDesign.lean) | Section V-A: smallest weight $w_R$, exchange loop, and Algorithm 1 optimality for $q = 1$ |
| [`Papers/arxiv-2609.33753/RedundantScheduleDesign.lean`](Papers/arxiv_2609_33753/RedundantScheduleDesign.lean) | Section V-B: Hamming distance, Algorithm 2, disjoint-block fallback, Algorithm 3, SM-NR $q$-baseline |
| [`Papers/arxiv-2609.33753/ComplexityAndPartialConn.lean`](Papers/arxiv_2609_33753/ComplexityAndPartialConn.lean) | Section V-C–D: complexity bounds, partial connectivity on `SimpleGraph (Fin M)`, Table III, Fig. 2(b) |

## Source & Attribution

- **Title**: *Concurrent Coded Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks*
- **Author(s)**: Zijian Zhang, Yuan Shen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.33753 (`arXiv:2609.33753v1`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
