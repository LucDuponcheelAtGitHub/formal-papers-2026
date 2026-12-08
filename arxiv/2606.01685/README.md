# Optimal Pebbling of the Hypercube

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lior Pachter, *"Optimal pebbling of the hypercube"* (`arXiv:2606.01685v2`).

## Source & Attribution

- **Title**: *Optimal pebbling of the hypercube*
- **Author**: Lior Pachter (Division of Biology and Biological Engineering; Department of Computing and Mathematical Sciences, California Institute of Technology)
- **Copyright**: Copyright © 2026 Lior Pachter, retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2606.01685 (`arXiv:2606.01685v2`, dated 2026-06-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_01685/` (re-exported via `Papers/arxiv_2606_01685.lean`), together with `README.md`, are an AI-generated formalization adapted from `arXiv:2606.01685v2` by translating and formalizing the paper's mathematical definitions, lemmas, propositions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, and theorem in `arXiv:2606.01685v2` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no unproved or conditional hypotheses:

1. **Main tight asymptotic order**: The optimal pebbling number $o(Q_n)$ of the $n$-dimensional hypercube $Q_n$ on $\{0, 1\}^n$ (`SimpleGraph.hypercubeGraph n`) satisfies
   \[
     o(Q_n) \;=\; \Theta\!\left(\left(\frac{4}{3}\right)^n\right).
   \]
2. **Weight-function lower bound**: The distance-halving weight $W_v(D) = \sum_{u \in V(Q_n)} D(u) 2^{-d(u, v)}$ is non-increasing under legal pebbling moves, satisfies $W_v(D) \ge 1$ for every solvable distribution $D$ and target $v$, and yields $o(Q_n) \ge (4/3)^n$ via $\sum_{v \in V(Q_n)} 2^{-d(u, v)} = (3/2)^n$.
3. **Probabilistic high-demand lemma**: Using binomial concentration on an annulus $[\lfloor n/3 \rfloor - w, \lfloor n/3 \rfloor + w]$ of width $w = \lceil A_{\mathrm{ann}} \sqrt{n \log(2/\delta)} \rceil$ and a bounded-increment lower-tail Chernoff bound with union bound over all $2^n$ targets, $o_T(Q_n) \le (1 + \delta) T (4/3)^n$ holds above the demand threshold with witnessing piles of size at least $2^{\lfloor n/3 \rfloor}$.
4. **Cartesian product composition and recursive upper bound**: Composing high-demand fiber distributions on $Q_a$ with a recursively constructed solvable distribution $D_m$ on $Q_m$ inside $Q_n \simeq_g Q_a \mathbin{\square} Q_m$ ($m = \lceil K \sqrt{n \log n} \rceil$, $a = n - m$, $\delta = n^{-2}$) preserves the minimum occupied pile-size invariant $\ge 2^{\lfloor n/5 \rfloor}$ and telescopes the multiplicative loss across dimensions $\ge N_0$ to yield $o(Q_n) = O((4/3)^n)$.
5. **Necessity of cooperation**: Any single-stack pebbling strategy induces a covering code in $Q_n$ whose total pebble count is at least $\min_{0 \le r \le n} 2^r \cdot 2^n / \sum_{i=0}^r \binom{n}{i} = \Omega(\sqrt{n}(4/3)^n)$ by Stirling's formula, exceeding $o(Q_n)$ by a factor of order $\sqrt{n}$.
6. **Certified explicit two-sided bounds**: Both for any integer or natural number $k$ satisfying the relational optimal-pebbling predicate and directly for the noncomputable function `SimpleGraph.optimalPebblingNumber`,
   \[
     \left(\frac{4}{3}\right)^n \;\le\; o(Q_n) \;\le\; C_{\mathrm{Lean}} \left(\frac{4}{3}\right)^n,
   \]
   with the paper's exact cutoff $N_0 = 36\,329\,454\,321\,664 = (128 \cdot 217^2)^2$ and explicit constant
   \[
     C_{\mathrm{Lean}} \;=\; \exp\!\left(\frac{4}{N_0^2}\right) \sum_{j = 0}^{N_0 - 1} 2^{\lfloor j / 5 \rfloor} \left(\frac{3}{2}\right)^j.
   \]

## Module Organization

| Paper section / labels | Module | Contents |
|:--- |:--- |:--- |
| Introduction & general graph pebbling | `PaperLib/Combinatorics/SimpleGraph/HammingGraph.lean`, `PaperLib/Combinatorics/GraphPebbling/{Defs,WeightBound,BoxProduct}.lean` | Hypercube graph $Q_n$, pebbling moves and multi-step sequences, $T$-solvability, $o(G)$ and $o_T(G)$, reachability-guarded Hurlbert--Chung weights, and box-product fiber composition on $G \mathbin{\square} H$. |
| Lower bound & Cooperation is necessary | `Papers/arxiv_2606_01685/LowerBound.lean` | Weight monotonicity on $Q_n$, $(4/3)^n \le o(Q_n)$, single-stack solvability `IsSingleStackSolvable`, covering-radius bounds on stack centers, and combinatorial/asymptotic $\Omega(\sqrt{n}(4/3)^n)$ single-stack lower bounds. |
| Upper bound: annulus concentration | `Papers/arxiv_2606_01685/AnnulusConcentration.lean`, `Papers/arxiv_2606_01685/HighDemand.lean` | Annulus radii and stack sizes, $\mathrm{Bin}(n, 1/3)$ concentration, bounded-increment Chernoff union bound, and the near-optimal high-demand lemma with pile-size invariant $\ge 2^{\lfloor n/3 \rfloor}$. |
| Upper bound: product step | `Papers/arxiv_2606_01685/ProductStep.lean` | Fiber-wise composition across $Q_{a + m} \simeq_g Q_a \mathbin{\square} Q_m$ and $o(Q_n) \le (1 + \delta)\lvert E \rvert (4/3)^a$. |
| Upper bound: recursion & Stirling estimates | `Papers/arxiv_2606_01685/RecursionBounds.lean`, `Papers/arxiv_2606_01685/UpperBound.lean` | Stirling mode bound on $\min_r 2^r 2^n / B(n, r)$, cutoff $N_0 = (128 \cdot 217^2)^2$ threshold estimates, recursive solvable family $D_n$, telescoping geometric loss bound, and $o(Q_n) = O((4/3)^n)$. |
| Main theorem & certified bounds | `Papers/arxiv_2606_01685/MainTheorem.lean`, `Papers/arxiv_2606_01685.lean` | $o(Q_n) = \Theta((4/3)^n)$, integer and natural relational predicates, certified two-sided bounds $(4/3)^n \le k \le C_{\mathrm{Lean}}(4/3)^n$, and umbrella re-export. |

## Related formalizations

- **Companion Lean formalization (Lior Pachter)** ([https://github.com/pachterlab/P_2026_2](https://github.com/pachterlab/P_2026_2)) — Original Lean formalization referenced in arXiv:2606.01685; this Lean 4 package is an independent AI-generated formalization from the paper.
