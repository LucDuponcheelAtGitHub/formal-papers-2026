# $K_{2, t+1}$-Free Graphs Containing an Optimal Number of $K_{t, t}$'s

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.02855v1` by Vladislav Taranchuk.

## Source & Attribution

- **Title**: *$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s*
- **Author(s)**: Vladislav Taranchuk
- **Copyright**: Copyright © 2026 Vladislav Taranchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02855 (`arXiv:2606.02855v1`, formalized version `arXiv:2606.02855v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every definition, construction, lemma, proposition, theorem, and concluding-remark bound in `arXiv:2606.02855v1` is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms:

- **Generalized Turán carrier**: `SimpleGraph.generalizedExtremalNumber` (`PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran`) together with vertex-count monotonicity and unlabelled $K_{t, t}$ copy counting (`PaperLib.Combinatorics.ExtremalGraphTheory.CompleteBipartiteCopy`).
- **Proposition 2.1 (`UpperBound.lean`, `prop_upBound`)**: For integers $2 \le t \le n$, $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \binom{n}{2} / (2 \binom{t}{2})$, proved by double counting unordered vertex pairs inside the parts of $K_{t, t}$ copies in a $K_{2, t+1}$-free graph.
- **Algebraic graph construction & Lemma 2.2 (`Construction.lean`, `gammaGraph`, `canonicalGammaGraph`, `gammaGraph_free_completeBipartiteGraph`)**: Explicit construction of $\Gamma_{t, e}$ on $\mathbb{F}_q \times R_L$ ($q = t^e$) from an $\mathbb{F}_t$-linearized polynomial $L \in \mathbb{F}_q[X]$ with $\dim_{\mathbb{F}_t}(\ker L) = 1$, loop removal vs. algebraic adjacency (`AlgAdj`), exact count $|\{v \in V : 2 v_2 = L(v_1^2)\}| = q$ across both odd characteristic and characteristic $2$, $K_{2, t+1}$-freeness, and canonical instantiation for every prime power $t$ and integer $e \ge 1$.
- **Lemma 2.3 & intersection dichotomy (`CommonNeighbors.lean`, `lemma_ktt`)**: Construction of the $\mathbb{F}_t$-affine lines $M$ and $N$ of size $t$ for non-adjacent pairs with distinct first coordinates, proof that $|M \cap N| \in \{0, 1\}$ yields either a $K_{t, t}$ subgraph or a complete tripartite $K_{1, t-1, t-1}$ subgraph, and unique recovery of degenerate $|M \cap N| = 1$ pairs.
- **Theorem 1.1 & Section 3 remarks (`MainTheorem.lean`, `thm_main`, `thm_main_isLittleO`, `tendsto_generalizedExtremalNumber_div`, `thm_main_bounds`)**: Asymptotic optimality $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) = (1 + o(1)) \frac{n^2}{2 t (t - 1)}$ for prime powers $t$ along $n = t^{2e - 1}$ ($e \to \infty$), explicit finite-$e$ two-sided bounds, the general-$n$ monotonicity lower bound $(1 - o(1)) \frac{n^2}{2 t^5 (t - 1)} \le \mathrm{ex}(n, K_{t, t}, K_{2, t+1)}$ (`exists_tendsto_zero_generalizedExtremalNumber_ge`), strict constant improvement over $\frac{1}{4 t^2 t!}$ for $t > 5$ (`leading_coeff_gt_pohoata_tidor_yu`), and equivalence properties for the open asymptotic conjecture (`SimpleGraph.CompleteBipartiteCopyTuranConjecture`, Section 3 Conjecture 3.1), which remains an unproved `Prop` definition and is not assumed by any theorem of the paper.

## Module Structure

- `Papers/arxiv_2606_02855.lean` — Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2606_02855/UpperBound.lean` — Proposition 2.1 and sharpness at $(t, n) = (2, 4)$.
- `Papers/arxiv_2606_02855/Construction.lean` — Graph $\Gamma_{t, e}$, Remark on algebraic adjacency, self-loop count, Lemma 2.2 ($K_{2, t+1}$-freeness), and canonical prime-power instantiation.
- `Papers/arxiv_2606_02855/CommonNeighbors.lean` — Lemma 2.3, affine-line intersection dichotomy, $K_{t, t}$ vs. $K_{1, t-1, t-1}$ subgraphs, and degenerate-pair recovery.
- `Papers/arxiv_2606_02855/MainTheorem.lean` — Theorem 1.1, Section 3 general-$n$ lower bound, constant comparison for $t > 5$, Conjecture 3.1 characterizations, and concrete prime-power non-vacuity checks.
- `## Formalization Notes` — Formalization notes log (`None.`).
