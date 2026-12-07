# Towards Lower Bounds for Geometric Spanners in High Dimension (`arXiv:2608.08706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards Lower Bounds for Geometric Spanners in High Dimension*
- **Author(s)**: Robert Krauthgamer, Nir Petruschka
- **Copyright**: Copyright © 2026 Robert Krauthgamer, Nir Petruschka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08706v1 (`arXiv:2608.08706v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Towards Lower Bounds for Geometric Spanners in High Dimension* (`arXiv:2608.08706v1`) by Robert Krauthgamer and Nir Petruschka. Every theorem, lemma, claim, remark, definition, and open question in the source preprint—including all external literature results cited inside the proofs (Motwani–Naor–Panigrahy [MNP06], the Mazur map [KP25], capped probabilistic decompositions in $\ell_p$ [KPS25], Alon–Schieber tree shortcutting, and the greedy spanner / Moore bound [ADDJS93])—is formalized and proved unconditionally on canonical `Mathlib` and `CslibFrontier` carriers, with zero custom axioms and zero `sorry`s.

### Upstream Library Reuse

- **`Mathlib`**: `PiLp` (`ℓ_p^d`), `EuclideanSpace` (`ℓ_2^d`), `SimpleGraph`, `SimpleGraph.Walk` (`IsPath`, `IsCycle`, `takeUntil`, `exists_isCycle_length_le_add_of_ne`), `Finpartition`, `PMF`, `MeasureTheory` (`MeasureSpace` / Lebesgue measure on `EuclideanSpace`), `intervalIntegral`, `Real.inner_le_Lp_mul_Lq` (Hölder's inequality).
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.BooleanAnalysis.{Fourier,Hypercontractivity,Noise}` and `CslibFrontier.Foundations.Analysis.LpNorm` (Boolean Fourier expansion and Bonami–Beckner hypercontractivity used to prove Theorem 2.1 / [MNP06]).
  - `CslibFrontier.Foundations.Combinatorics.Hoeffding` (Hoeffding's inequality used in Theorem 2.1 / [MNP06]).
  - `CslibFrontier.Probability.JohnsonLindenstrauss` (`Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`, used inside the $\ell_p$ diameter-halving step for Theorem 4.5).

## Formalized Results

All declarations live in `namespace Papers.arxiv_2608_08706` and are re-exported by `Papers/arxiv_2608_08706.lean`. Numbering below matches the compiled LaTeX numbering of `arXiv:2608.08706v1` (where theorems, lemmas, claims, definitions, remarks, and questions share one counter per section).

| Source item | Lean declaration(s) (`Papers.arxiv_2608_08706.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Spanners & hop-spanners (§1) | `IsGeometricSpanner`, `IsHopGeometricSpanner`, `IsSteinerHopSpanner` | `Defs.lean` | Metric spanners, $h$-hop spanners, and Steiner $h$-hop spanners |
| Question 1.1 | `SparseEuclideanSpannerQuestion` | `Defs.lean` | Open question on $O(1)$-spanners with $n^{1+o(1)}$ edges in $\ell_2$ |
| Theorem 1.2 | `two_hop_hypercube_lower_bound`, `two_hop_hypercube_lower_bound_large_ratio`, `exists_star_two_hop_spanner_lt_two_pow`, `nonvacuity_two_hop_hypercube` | `SpannerLowerBound.lean` | Steiner $2$-hop $t$-spanner lower bound $\Omega((2^d)^{1+\Omega(1/t)})$ on $(\{0,1\}^d,\|\cdot\|_1)$ + star sharpness witness (see Formalization Notes) |
| Theorem 1.3 | `hop_reduction`, `hop_reduction_ten`, `nonvacuity_hop_reduction` | `HopReduction.lean` | Arbitrary metric spanners yield $(\lfloor 6t\rfloor+4)$-hop $(6t+4)$-spanners (and $10t$-hop $10t$-spanners) of size $120n(\mu+\log n)$ |
| Metric net (§2) | `IsMetricNet`, `IsMetricNetIn`, `exists_isMetricNetIn_finset` | `Defs.lean` | $r$-nets and existence of finite $r$-nets |
| LSH family (§2) | `IsLSHFamily` | `Defs.lean` | $(r, R, p, q)$-locality-sensitive hash families |
| Theorem 2.1 ([MNP06]) | `mnp_lsh_lower_bound` | `MNP06.lean` | Unconditional LSH lower bound $\rho \ge \frac{1}{2c} - O(\dots)$ on the Hamming cube via hypercontractivity + Hoeffding |
| Lemma 3.1 | `lsh_from_two_hop_steiner_spanner`, `lsh_from_two_hop_steiner_spanner_lp` | `SpannerLowerBound.lean` | Constructing an LSH family from a Steiner $2$-hop $t$-spanner |
| Remark 3.2 | `two_hop_hypercube_lower_bound_lp`, `two_hop_hypercube_lower_bound_l2` | `SpannerLowerBound.lean` | Extension to $(\{0,1\}^d,\|\cdot\|_p)$ ($1 \le p < \infty$), recovering $\Omega((2^d)^{1+\Omega(1/t^2)})$ for $\ell_2$ |
| Theorem 4.1 | `hop_reduction_aspect_ratio` | `HopReduction.lean` | Aspect-ratio-dependent hop reduction ($(\lfloor 4t\rfloor+2)$-hop $(4t+2)$-spanner with $8\mu n(1+\log\Phi)$ edges) |
| Claim 4.2 | `activeNetPoints`, `sum_active_card_le_ten_mul` | `TreeShortcutting.lean` | Sum of active net-point counts across all scales is at most $10n$ |
| Alon–Schieber tree shortcutting (§4) | `exists_tree_shortcutting` | `TreeShortcutting.lean` | $2$-hop ancestor shortcutting with at most $|V|\lfloor\log_2|V|\rfloor$ edges |
| Theorem 4.3 | `lp_spanner_from_l2_spanner`, `nonvacuity_lp_from_l2` | `LpReduction.lean` | Reduction from $\ell_p$ ($2 < p < \infty$) spanners to $\ell_2$ spanners unconditionally for all $t \ge 1$ |
| Definition 4.4 | `IsBoundedDiamPartition`, `samePartProb`, `IsCappedDecomp`, `AdmitsCappedDecomp` | `Defs.lean` | $(\tau, \Delta, \eta)$-capped and $(\tau, \eta)$-capped probabilistic decompositions |
| Theorem 4.5 ([KPS25]) | `lp_capped_decomp`, `not_lp_capped_decomp_unbounded_t` | `CappedDecomp.lean`, `LpReduction.lean` | Repaired $(O_{p,c}(\sqrt{t}), n^{-1/t})$-capped decomposition for $1 \le t \le c\log n$ + counterexample for unbounded $t$ (see Formalization Notes) |
| Theorem 4.6 ([KP25]) | `mazur_embedding` | `Mazur.lean` | Shifted and scaled Mazur map $M_X : X \to \ell_2$ for bounded-diameter $X \subset \ell_p$ ($2 < p < \infty$) |
| Theorem A.1 | `three_hop_hypercube_spanner`, `three_hop_hypercube_spanner_log` | `ThreeHopHypercube.lean` | $3$-hop $128$-spanner for $(\{0,1\}^d,\|\cdot\|_1)$ with $\le 4 \cdot 2^d (\log d + 1)$ edges (all $d \ge 1$) and $\le 12 \cdot 2^d \log d$ edges ($d \ge 2$) via binary Hamming codes |
| Theorem B.1 | `greedy_spanner_lower_bound_of_girth`, `greedy_spanner_not_optimal`, `nonvacuity_greedy_spanner` | `GreedySpanner.lean` | Greedy $t$-spanner on $\{e_1,\dots,e_n\} \subset \ell_p^n$ ($1 \le p \le \infty$) can output $\ge |E(G_{n,t})|$ edges; plus greedy spanner girth and Moore upper bound (`greedySpanner_hasGirthGt`, `edgeSet_ncard_le_moore`, `exists_greedy_spanner_moore`) |

## Modules

- `Papers/arxiv_2608_08706.lean` — Top-level entry point re-exporting all 11 submodules.
- `Papers/arxiv_2608_08706/Defs.lean` — Core definitions, semantic API lemmas, metric nets, aspect ratio, Hamming cubes, LSH, and capped decompositions.
- `Papers/arxiv_2608_08706/MNP06.lean` — Proof of Theorem 2.1 ([MNP06]) via `CslibFrontier` hypercontractivity and Hoeffding's inequality.
- `Papers/arxiv_2608_08706/SpannerLowerBound.lean` — Lemma 3.1, Theorem 1.2 (all-`(d,t)` and large-`d/t` forms + star sharpness witness), Remark 3.2, and non-vacuity witness.
- `Papers/arxiv_2608_08706/TreeShortcutting.lean` — Graph lifting/projection helpers, Claim 4.2, and Alon–Schieber $2$-hop tree shortcutting.
- `Papers/arxiv_2608_08706/HopReduction.lean` — Theorem 4.1, pruned-tree shortcutting, Theorem 1.3 (`hop_reduction`, `hop_reduction_ten`), and non-vacuity witness.
- `Papers/arxiv_2608_08706/Mazur.lean` — Proof of Theorem 4.6 (shifted and scaled Mazur map).
- `Papers/arxiv_2608_08706/BallCarving.lean` — Euclidean ball-intersection volume ratio and finite recursive Euclidean ball carving.
- `Papers/arxiv_2608_08706/CappedDecomp.lean` — Finite geometric MPX initialization, partition refinement, and repaired Theorem 4.5 (`lp_capped_decomp`).
- `Papers/arxiv_2608_08706/LpReduction.lean` — Counterexample to the unbounded-$t$ formulation of Theorem 4.5 (`not_lp_capped_decomp_unbounded_t`), Theorem 4.3 (`lp_spanner_from_l2_spanner`), and unconditional non-vacuity witness (`nonvacuity_lp_from_l2`).
- `Papers/arxiv_2608_08706/ThreeHopHypercube.lean` — Binary Hamming codes, block decomposition, stars-and-bars degree bound, and Theorem A.1.
- `Papers/arxiv_2608_08706/GreedySpanner.lean` — Greedy spanner algorithm, standard basis vectors in $\ell_p^n$, Theorem B.1, and the classical `[ADDJS93]` greedy spanner girth and Moore upper bound.

## Formalization Notes

During formalization of `arXiv:2608.08706v1`, two minor boundary-regime conditions in stated results required explicit clarification; both admit clean repairs with compiling Lean witnesses under standard Lean axioms, and every downstream result in the paper holds unconditionally as stated:

1. **Upper bound $t = O(\log n)$ in Theorem 4.5 (`arXiv:2608.08706v1`, §4.1)**:
   - *Observation*: Theorem 4.5 is stated for all $t \ge 1$ without an upper bound on $t$ relative to $\log n$: *"For every $p > 2$ and $t \ge 1$, every $n$-point subset of $\ell_p$ admits an $(O_p(\sqrt{t}), n^{-1/t})$-capped decomposition."* Taking the $1$-dimensional unit grid $X = \{0, 1, \dots, n - 1\} \subset \ell_p^1$, scale $\Delta = n - 2$, and $n = \lceil C\sqrt{t}\rceil + 2$ forces every adjacent pair $\{i, i+1\}$ to lie within $\Delta / (C\sqrt{t})$ while $0$ and $n-1$ cannot share a cluster; summing separation probabilities along the chain gives $1 \le (n-1)(1 - n^{-1/t}) \le n \log n / t$, which fails for sufficiently large $t$ (relative to $n$).
   - *Compiling disproof*: `Papers.arxiv_2608_08706.not_lp_capped_decomp_unbounded_t` (`LpReduction.lean`), proved under standard Lean axioms for every $2 < p < \infty$ and every $C > 0$.
   - *Sharp repair and downstream preservation*: `Papers.arxiv_2608_08706.lp_capped_decomp` (`CappedDecomp.lean`) establishes the $(O_{p,c}(\sqrt{t}), n^{-1/t})$-capped decomposition for every $c > 0$ and all $1 \le t \le c\log n$. In the proof of **Theorem 4.3** (`Papers.arxiv_2608_08706.lp_spanner_from_l2_spanner`, `LpReduction.lean`), capping the decomposition parameter at $t' = \min(2t, \log_2 n) \in [1, 2\log n]$ preserves both $\sqrt{t'} \le \sqrt{2t}$ and $n^{1/t'} \le 2 n^{1/(2t)}$ while querying the $\ell_2$-spanner oracle at $2t$, so Theorem 4.3 holds unconditionally for **all** $t \ge 1$.

2. **Leading constant in Theorem 1.2 for small $d / t$ (`arXiv:2608.08706v1`, §1.1 and §3)**:
   - *Observation*: Theorem 1.2 is stated for every $d \ge 1$ and $t \ge 1$ with lower bound $2^{d(1 + \Omega(1/t))}$ (and the proof in §3 assumes $t \ll d$ so that the radius $r = d/(4t)$ satisfies $1 \le r$). When $t$ is large relative to $d$ (for instance $t = 2d$), the star graph centered at $0^d$ is a $2$-hop $t$-spanner of $(\{0, 1\}^d, \|\cdot\|_1)$ with only $2^d - 1 < (2^d)^{1 + c/t}$ edges for every $c > 0$.
   - *Compiling sharpness witness*: `Papers.arxiv_2608_08706.exists_star_two_hop_spanner_lt_two_pow` (`SpannerLowerBound.lean`), proved under standard Lean axioms for every $d \ge 1$ and $c > 0$.
   - *Formalized forms*: We prove both `Papers.arxiv_2608_08706.two_hop_hypercube_lower_bound` (holding for **all** $d \ge 1$ and $t \ge 1$ with an explicit leading constant $c_1 > 0$: $c_1 (2^d)^{1 + c_2 / t} \le |E(G)|$) and `Papers.arxiv_2608_08706.two_hop_hypercube_lower_bound_large_ratio` (holding with leading constant $1$: $(2^d)^{1 + c / t} \le |E(G)|$ whenever $d \ge C_0 t$).
