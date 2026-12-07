# Formalization of `arXiv:2602.17627v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Joseph D. Lakey, *"Towards direct $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial sums"* (`arXiv:2602.17627v1`, `jdl_gabardo_plain.tex`).

## Source & Attribution

- **Title**: *Towards direct $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial sums*
- **Author(s)**: Joseph D. Lakey
- **Copyright**: Copyright © 2026 Joseph D. Lakey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17627 (`arXiv:2602.17627v1`, submitted 2026-02-19); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved definitions, propositions, lemmas, open-conjecture statements, formal refutations, and certified matrix bounds in this formalization are verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. In Section 3.2, the single-block node-reduction proof step in Proposition 7 (`jdl_gabardo_plain.tex:410-418`) is formally refuted at $N = 3$ (`Papers.arxiv_2602_17627.node_reduction_norm_nondecrease_refuted`, `Papers.arxiv_2602_17627.single_block_node_reduction_false`, `Papers.arxiv_2602_17627.block_optimizer_l1_sum_refuted`); see [Formalization Notes](#formalization-notes) for these refutations and the affected downstream claims. The sound partial cases ($L = 0$ and $N \le 2$) and all other sections of the preprint are formalized.

1. **Unconditionally proved results & open-conjecture statements**:
   - Orthonormality and completeness of the Paley–Walsh Hilbert basis in $L^2[0, 1]$, Kronecker recursion and unit operator norm of $\mathrm{WH}_N$, finite Walsh–Fourier transform/inversion on dyadic step subspaces $\mathcal{D}_N$, density of $\bigcup_N \mathcal{D}_N$, exact operator norm identity $\|S_\Phi\|_{L^2 \to L^2} = \|W_{N, \Phi_N}\|$, XOR column invariance, and column prefix orthogonality (Lemma 2).
   - Exact equivalence of `DyadicUniformBoundConjecture` (Conjecture 1) with uniform DTWH bounds `‖dyadicTruncatedWH N r‖ ≤ 1 + √2 / 2`, and equivalence of `GeneralUniformBoundConjecture` (Conjecture 3) with uniform TWH bounds on `linearizedWalshPartialSum`.
   - Critical-point calculus and first-octant sphere optimization (Proposition 9, Appendix A), establishing both the exact critical-point value identity `F(α, β) = A² + C x (γ / α) = B² + C y (γ / β)` and existence/strict interiority of global unit-sphere maximizers (`exists_positive_maximizer_twoBranchSphereForm`).
   - DTWH branching and node characterization (Definition 5), complete-branch XOR uniqueness (`exists_xorFin_eq_standardTruncatedExp_of_isCompleteBranch_univ`), and unconditional optimality `‖W_{N, r}‖ ≤ ‖W_N^{\mathrm{opt}}‖` for all node-free or single-branch DTWH matrices.
   - Sound partial cases of Proposition 7: the $L = 0$ reduction from `OneNodeConjecture N` (`oneNodeReduction_at_zero_of_oneNodeConjecture`, proved non-vacuous on $B_{2, 0}$ via `oneNodeReduction_at_zero_nonvacuous`), and unconditional optimality of $W_N^{\mathrm{opt}}$ for $N \le 2$ (`opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`).
   - Formal refutations at $N = 3$, $L = 1$, $b = 0$ of the single-block node-reduction norm-nondecrease step (`node_reduction_standing_nonvacuous`, `node_reduction_norm_nondecrease_refuted`, `single_block_node_reduction_false`) and of the block-optimizer $\ell^1$-sum comparison (`exists_unit_maximizer_dyadicBlock310`, `block_optimizer_l1_sum_refuted`).
   - Symmetric level matrix $M_N$, Collatz–Wielandt operator norm bounds, exact intertwiner $\|W_N^{\mathrm{opt}}\| = \|M_N\|$, universal strict bound $\|W_N^{\mathrm{opt}}\| < 1 + \sqrt{2}/2$, asymptotic convergence $\|W_N^{\mathrm{opt}}\| \to 1 + \sqrt{2}/2$ (Figure 2), strict monotonicity $\|W_N^{\mathrm{opt}}\| < \|W_{N+1}^{\mathrm{opt}}\|$, eigenvector $\ell^1$ correspondence (Equation (13)), left-half identity (Equation (14)), and polynomial recurrences (Equations (15)–(17)).
   - Two-branch matrices $B_{N-1, K}$ and their Kronecker block form (Equation (2)), norm-squared expansion (Equations (3)–(4), Table 1), unconditional boundary bounds $\|B_{N-1, N-1}\| = \|W_{N-1}^{\mathrm{opt}}\| < \|W_N^{\mathrm{opt}}\|$ and $\|B_{0, 0}\| = 1 < \|W_1^{\mathrm{opt}}\|$, and explicit verification of $B_{2, 0}$.
   - Non-dyadic trimmed matrices $B_{N-1, N-1}^{\mathrm{trim}}$ (Figure 9), exact closed-form total correlations $T_{W_N^{\mathrm{opt}}}$, $T_{B_{N-1, N-1}}$, $T_{B_{N-1, N-1}^{\mathrm{trim}}}$, the $N = 7$ chain $T_{B_{6,6}} < T_{W_7^{\mathrm{opt}}} < T_{B_{6,6}^{\mathrm{trim}}}$, the $(2N)\times(2N)$ level Gram reduction, and certified Euclidean operator norm comparisons $\|B_{3,3}^{\mathrm{trim}}\| < 1.363 < \|W_4^{\mathrm{opt}}\|$ and $\|W_7^{\mathrm{opt}}\| < 1.4744 < \|B_{6,6}^{\mathrm{trim}}\| < 1.4749 < \|W_8^{\mathrm{opt}}\|$.

2. **Open conjectures**:
   - `DyadicUniformBoundConjecture` (Conjecture 1), `GeneralUniformBoundConjecture` (Conjecture 3), `OneNodeConjecture` (Conjecture 6), and `BnkOptConjecture` (Conjecture 8) are defined as `Prop` predicates, without custom axioms.

3. **Empirical figures & heuristic observations**:
   - Figures 2, 3, and 9 illustrate structural matrices and certified/asymptotic norms formalized in `Branching.lean`, `LevelIntertwiner.lean`, `TwoBranch.lean`, and `NonDyadic.lean`.
   - Figures 4–8 and the qualitative scaling remarks in Sections 4–5 ($c_0(N) \lesssim N^{-p}$, $\beta \sim 2^{(K-N)/2}$, empirical monotonicity in $K$) are numerical evidence supporting `BnkOptConjecture` rather than formalizable theorem claims.

## Module Map

- [Papers/arxiv_2602_17627.lean](Papers/arxiv_2602_17627/): umbrella export module importing all ten component modules.
- [WalshSystem.lean](Papers/arxiv_2602_17627/WalshSystem.lean): Paley–Walsh system on $L^2[0, 1]$, $\mathrm{WH}_N$, dyadic step subspaces $\mathcal{D}_N$, linearized partial sums $S_\Phi$, TWH/DTWH matrices, $\|S_\Phi\| = \|W_{N,\Phi_N}\|$, XOR equivalence, Lemma 2, and Conjectures 1 and 3.
- [CriticalPoint.lean](Papers/arxiv_2602_17627/CriticalPoint.lean): two-branch objective $F(\alpha, \beta, x, y)$, partial/Fréchet derivatives, Proposition 9 / Appendix A critical-point identities, and existence/interiority of global first-octant sphere maximizers.
- [Branching.lean](Papers/arxiv_2602_17627/Branching.lean): standard truncation $W_N^{\mathrm{opt}}$, branching definitions, complete-branch XOR uniqueness, node-free optimality, Conjecture 6 (`OneNodeConjecture`), and structural block lemmas.
- [LevelMatrix.lean](Papers/arxiv_2602_17627/LevelMatrix.lean): symmetric $(N+1)\times(N+1)$ level matrix $M_N$, Collatz–Wielandt bounds, $\|M_N\| < 1 + \sqrt{2}/2$, convergence, $N \in \{1, 4, 7, 8\}$ certified norms, and eigenvector polynomial recurrences.
- [Proposition7.lean](Papers/arxiv_2602_17627/Proposition7.lean): sound partial cases of Proposition 7, comprising the $L = 0$ bridge to `OneNodeConjecture` (`oneNodeReduction_at_zero_of_oneNodeConjecture`, `oneNodeReduction_at_zero_nonvacuous`) and the unconditional $N \le 2$ optimality theorem (`opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`).
- [NodeReductionRefutation.lean](Papers/arxiv_2602_17627/NodeReductionRefutation.lean): standing-hypothesis non-vacuity and formal refutation at $N = 3$ of the single-block node-reduction norm-nondecrease proof step (`node_reduction_standing_nonvacuous`, `node_reduction_norm_nondecrease_refuted`, `single_block_node_reduction_false`).
- [BlockOptimizerRefutation.lean](Papers/arxiv_2602_17627/BlockOptimizerRefutation.lean): existence of nonnegative block unit maximizers (`exists_unit_maximizer_dyadicBlock310`) and formal refutation at $N = 3$ of the block-optimizer $\ell^1$-sum comparison (`block_optimizer_l1_sum_refuted`).
- [LevelIntertwiner.lean](Papers/arxiv_2602_17627/LevelIntertwiner.lean): isometric level lifting $J_N$, intertwiner $W_N^{\mathrm{opt}} J_N = J_N M_N$, $\|W_N^{\mathrm{opt}}\| = \|M_N\|$, strict monotonicity, and eigenvector $\ell^1$ correspondence.
- [TwoBranch.lean](Papers/arxiv_2602_17627/TwoBranch.lean): two-branch matrices $B_{N-1, K}$, Kronecker block form, norm-squared expansion, `BnkOptConjecture`, unconditional $K = N - 1$ and $(1, 0)$ bounds, and $B_{2, 0}$.
- [NonDyadic.lean](Papers/arxiv_2602_17627/NonDyadic.lean): total correlation, trimmed matrices $B_{N-1, N-1}^{\mathrm{trim}}$, closed-form total correlations and $N = 7$ chain, $(2N)\times(2N)$ level Gram reduction, and certified $N = 4, 7, 8$ norm bounds.

## Notation and Typographic Notes in Source

The following minor notational/typographic slips in `jdl_gabardo_plain.tex` (`arXiv:2602.17627v1`) are resolved cleanly by the formal definitions:
- Line 240 prints `t = k / N` (line 241 writes the intended `k / 2^N`); line 254 writes `2^{N/2}\mathbf{1}_{N,k}` in the local average formula rather than $L^1$-normalized $2^N \mathbf{1}_{I_{N,k}}$.
- Line 355 describes $T_{N-1, K}$ as having top entry in each "row" rather than each column (`twoBranchTailMatrix`).
- Line 434 (Conjecture 8) writes $K = 0, \dots, N$, whereas $T_{N-1, K}$ has $2^{N-1} - 2^K$ columns (`0 \le K \le N - 1`, `BnkOptConjecture`).
- Lines 518–524 write $F = F_2 + F_1$ with $F_1$ defined without the factor of $2$ present in Equation (5) (`twoBranchObjective_eq_add` records `F = F₂ + 2 * F₁`).
- Line 562 (Proposition 9) implicitly requires the open-disk condition $\alpha^2 + \beta^2 < 1$ so that $\gamma = \sqrt{1 - \alpha^2 - \beta^2} > 0$ (`twoBranchObjective_eq_at_criticalPoint`).
- Line 578 omits the exponent $2$ on $\|W_{N-1}^{\mathrm{opt}}\|$ when comparing $A^2(N - 1, \mathrm{null})$ against $\|W_{N-1}^{\mathrm{opt}}\|^2$.
- Line 632 writes the summation upper limit as $N$ instead of $K$ in $\|\mathbf{y}\|_1$, and line 634 omits `\|` before `\mathbf{x}`.
- Line 730 writes $2^{N/2} \lambda(N-1) c_0(N-1)$ instead of $2^{(N-1)/2} \lambda(N-1) c_0(N-1)$ for $\|\mathbf{x}(N-1, N-1)\|_1$.
- Lines 744–745 (Equation (16)) omit the overall factor $c_0$ present in the prose on line 752 (`eigenvector_poly_expansion`).

## Formalization Notes

### Statement and Proof Notes — `arXiv:2602.17627v1`

This section records verified mathematical discrepancies in `jdl_gabardo_plain.tex` (`arXiv:2602.17627v1`) encountered during formalization, together with the formal refutations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Single-Block Node-Reduction Proof Step in Proposition 7 (`jdl_gabardo_plain.tex:410-418`)

- **Compiled source claim**: In the proof of Proposition 7 (`jdl_gabardo_plain.tex:410-418`), after choosing a deepest nodal level $L < N$ and replacing the bifurcated exponents inside one nodal level-$L$ dyadic block $\mathcal{B}$ so as to eliminate its node(s) while fixing all truncation lengths outside $\mathcal{B}$, the text asserts:
  1. Keeping the unit vector $\mathbf{c}$ fixed outside $\mathcal{B}$ at a block-maximizer $\mathbf{c}_{\mathcal{B}}$ of $\|W_{\Phi, \mathcal{B}} \mathbf{c}_{\mathcal{B}}\|$ does not decrease $\|W_\Phi \mathbf{c}\|^2$, concluding $\|W_{\Phi'}\| \ge \|W_\Phi\|$ (`lines 410–414, 418`);
  2. For that block-maximizer comparison, the $\ell^1$/coefficient sum over columns in $\mathcal{B}$ above (or at/above) level $L$ is not smaller after single-branch replacement than before (`lines 415–417`).
  (In the same paragraph, `line 411` also prints `\Phi(g)=\Phi(g)` for `\Phi'(g)=\Phi(g)`, and `line 415` writes `\Phi(g) \ge 2^L` vs `\Phi(g) < 2^L` where nodal columns have length `2^L`.)
- **Verified counterexamples ($N = 3$, $L = 1$, $b = 0$)**: Under all standing definitions and assumptions (verified jointly inhabited by `Papers.arxiv_2602_17627.node_reduction_standing_nonvacuous` in [NodeReductionRefutation.lean](Papers/arxiv_2602_17627/NodeReductionRefutation.lean) and `Papers.arxiv_2602_17627.exists_unit_maximizer_dyadicBlock310` in [BlockOptimizerRefutation.lean](Papers/arxiv_2602_17627/BlockOptimizerRefutation.lean)), both claims fail strictly:
  1. **Standing-hypothesis non-vacuity (`Papers.arxiv_2602_17627.node_reduction_standing_nonvacuous`)**: For $N = 3$, $L = 1$, $\mathcal{B} = \mathrm{dyadicBlock}\ 3\ 1\ 0 = \{0, 1, 2, 3\}$, and $r_0 = ![0, 3, 0, 3, 1, 1, 2, 3]$, the deepest nodal level of $r_0$ is $L = 1$, $\mathcal{B}$ has a unique nodal level at $1$ (`HasNodeAtLevelOn 3 r₀ B 1`), every branch above the node on $\mathcal{B}$ is complete (`IsCompleteAboveNodeOn 3 r₀ B 1`), and no column outside $\mathcal{B}$ is branch-aligned with $\mathcal{B}$ (so $\mathcal{C} = \mathcal{B}$).
  2. **Refutation of norm nondecrease (`Papers.arxiv_2602_17627.node_reduction_norm_nondecrease_refuted`, `Papers.arxiv_2602_17627.single_block_node_reduction_false`)**: We have $\|W_{3, r_0}\|^2 \ge 16247/10000 > 162465/100000$ ($\approx 1.62472$), whereas **every** replacement $r'$ agreeing with $r_0$ outside $\mathcal{B}$ satisfies $\|W_{3, r'}\| < \|W_{3, r_0}\|$ ($\|W_{3, r'}\|^2 < 162465/100000$) across:
     - all length-preserving node eliminations on $\mathcal{B}$ keeping $1 \le r'(j)$ on $\{1, 3\}$ (giving the 5 matrices `![0,1,0,1,...]`, `![0,1,0,2,...]`, `![0,2,0,1,...]`, `![0,1,0,3,...]`, `![0,3,0,1,...]`, max $\approx 1.62460$),
     - all complete single-branch replacements `IsCompleteBranch 3 r' B` (`![3,2,1,1]`, `![2,3,1,1]`, `![1,1,3,2]`, `![1,1,2,3]` on $\mathcal{B}$, each $\approx 1.53908$), and
     - all XOR shifts of $W_2^{\mathrm{opt}}$ on $\mathcal{B}$ (`![2,1,0,0]`, `![1,2,0,0]`, `![0,0,2,1]`, `![0,0,1,2]`).
     Hence single-block node reduction fixing columns outside $\mathcal{B}$ does not hold even for the full matrix operator norm (`single_block_node_reduction_false`).
  3. **Refutation of block-optimizer $\ell^1$-sum comparison (`Papers.arxiv_2602_17627.block_optimizer_l1_sum_refuted`)**: On $\mathcal{B} = \{0, 1, 2, 3\}$ at $N = 3, L = 1$, for every unit maximizer $\mathbf{c}$ of $\|W_{r, \mathcal{B}} \mathbf{c}\|$ (guaranteed to exist with nonnegative entries by `exists_unit_maximizer_dyadicBlock310`):
     - On $r_0 = ![0, 3, 0, 3, 1, 1, 2, 3]$, both $\sum_{1 < r_0(j)} |c_j|$ and $|\sum_{1 < r_0(j)} c_j|$ (and likewise for $1 \le r_0(j)$) are $\ge 1.34$ ($\approx 1.3535$), strictly larger than for every $r < 1$-preserving node elimination ($\le 1.2554 < 1.34$) and (for $1 < r(j)$) every complete single-branch replacement ($\le 1.2554 < 1.34$).
     - On $r_1 = ![3, 1, 3, 1, 1, 1, 2, 3]$ (where all columns in $\mathcal{B}$ satisfy $r_1(j) \ge 1$), the total $\ell^1$ and signed sums $\sum_{j \in \mathcal{B}} |c_j| = |\sum_{j \in \mathcal{B}} c_j|$ ($\approx 1.9465$) strictly exceed those of every complete single-branch replacement ($\le 1.8594 < 1.90$).
- **Scope and downstream handling**: Because general-$N$ Proposition 7 (`jdl_gabardo_plain.tex:404-419`, reduction of arbitrary DTWH matrices $\|W_{N, r}\| \le \|W_N^{\mathrm{opt}}\|$ from Conjecture 6 via single-block node reduction) depends strictly on this refuted single-block node-reduction argument, general-$N$ Proposition 7 and its downstream conditional implication from Conjecture 6 to Conjecture 1 are omitted from the formalization (without introducing unproved assumptions or vacuously conditional wrappers). The sound partial cases remain proved unconditionally in `Papers/arxiv_2602_17627/Proposition7.lean`: the $L = 0$ reduction from `OneNodeConjecture N` (`oneNodeReduction_at_zero_of_oneNodeConjecture`, with non-vacuity witness `oneNodeReduction_at_zero_nonvacuous` and `oneNodeReduction_at_zero_twoBranchExp_three_zero`) and the unconditional optimality of $W_N^{\mathrm{opt}}$ for $N \le 2$ (`opNorm_dyadicTruncatedWH_le_standardTruncatedWH_of_le_two`).
