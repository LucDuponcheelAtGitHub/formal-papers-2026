# Completing the rank identity for Hadamard powers of Euclidean distance matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Completing the rank identity for Hadamard powers of Euclidean distance matrices*
- **Author(s)**: Boris Horvat, Alen Orbanić, Iztok Kavkler
- **Copyright**: Copyright © 2026 Boris Horvat, Alen Orbanić, Iztok Kavkler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09671v1 (`arXiv:2607.09671v1`; `math.RA`, `math.CO` (2026); manuscript dated 30 May 2026; submitted `2026-05-31`, updated `2026-07-14`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems compile in **Lean with standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms.

* **Formalized in full (Sections 1–3)**:
  * Section 1 (`sec:intro`, `eq:V`) and Section 2 (`sec:prelim`): Euclidean distance matrices $D$, entrywise Hadamard powers $D^{(n)}$, polynomial space dimensions $\dim \mathbf{H}^k_{\mathbb{R}^d}$ and $\dim \mathbf{P}^n_{\mathbb{R}^d}$, the Kelvin-augmented polynomial space $V$, and the image inclusion $\mathrm{im}\, D^{(n)} \subseteq \mathrm{ev}_X(V)$.
  * Section 3.1 (`sec:basis`, `def:blocks`): three-block index partition (`A`, `B`, `C`), ascending degree ordering in Block `A`, descending degree ordering in Block `C`, linear independence, spanning, basis construction, dimension $R_d^n = \binom{d+n}{d} + \binom{d+n-1}{d}$, and evaluation matrix $\Phi_V$.
  * Section 3.2 (`sec:factorisation`, `eq:trinomial`, `lem:factorisation`): trinomial expansion of the kernel $K(\mathbf{x}, \mathbf{y}) = \|\mathbf{x}-\mathbf{y}\|^{2n}$, construction and uniqueness of the universal matrix $M$, and the factorisation $D^{(n)} = \Phi_V M \Phi_V^T$.
  * Section 3.3 (`sec:block-structure`, `eq:M-homogeneity`, `eq:M-block`, `eq:det-M`): degree-pairing sparsity, block-diagonal structure of $M_{AC}$, permutation parity $(-1)^{|A|}$, and determinant formula $\det M = (-1)^{|A|} \det(M_{BB}) (\det M_{AC})^2$.
  * Section 3.4 (`sec:nonsingular`, `lem:gram`, `lem:block-positive`): weighted Gram positivity, uniform positivity $(-1)^k M^{(k)} \succ 0$ with explicit Loewner diagonal lower bound $2^k \binom{n}{k} \mathrm{diag}\!\bigl(\binom{k}{\alpha}\bigr)$, nonsingularity of $M$, and the $d = 1$ anti-diagonal determinant identity $\det M = \prod_{a=0}^{2n} \binom{2n}{a}$.
  * Section 3.5 (`thm:main`, `rem:geometric`): upper rank bound $\mathrm{rank}\, D^{(n)} \le R_d^n$, exact characterization of equality and strict inequality via annihilating polynomials in $V$ and Kelvin-extended pairs $(p, q) \in \mathbf{P}^n_{\mathbb{R}^d} \times \mathbf{P}^{n-1}_{\mathbb{R}^d}$, inductive existence of full-rank pairwise distinct configurations for $m \ge R_d^n$, nonvanishing minor polynomials, and Lebesgue and product-distribution measure-zero / almost-everywhere rank attainment for $m \ge R_d^n$.
  * Explicit planar verification (`d = 2`, `n = 1`, `m = 4`, `R_2^1 = 4`): pairwise distinct configurations attaining full rank (`fullRankConfig`) and strict rank deficiency via an annihilating circle (`cocircularConfig`).
* **Formalization generalities and explicit hypotheses**:
  * Section 2's standing positivity assumptions $d, n \ge 1$ are passed explicitly as `(hd : 0 < d)` and `(hn : 0 < n)` wherever mathematically required (combinatorial degree-dimension identities and Kelvin degree $n - 1$).
  * The main rank-identity characterizations hold for arbitrary configurations `X : Fin m → EuclideanSpace ℝ (Fin d)` without requiring pairwise distinctness, generalizing `thm:main`; pairwise distinctness (`Function.Injective X`) is proved explicitly for generic configurations (`exists_distinct_rank_edmHadamardPow_eq`) and both planar witnesses.
* **Outside theorem scope (Section 4)**:
  * Section 4 (`sec:conclusion`) reports dense NumPy checks for $d, n \le 7$ (including the spherical rank drop to $S_d^n$) and poses finding a closed-form expression for $\det M$ for general $d$ and $n$ as an open problem; neither the numerical experiments nor the open determinant conjecture is formalized as a theorem.

## Module Architecture

| Module | Mathematical Role | Source Sections |
|:--- |:--- |:--- |
| [BasisOrdering.lean](Papers/arxiv_2607_09671/BasisOrdering.lean) | EDM & Hadamard power, combinatorics, 3-block index `BasisIdx` and block ordering | Sections 1–2, 3.1 |
| [PolynomialSpace.lean](Papers/arxiv_2607_09671/PolynomialSpace.lean) | Norm-squared polynomial, Kelvin subspace, space $V$, 3-block basis & dimension | Sections 1, 3.1 |
| [KelvinLift.lean](Papers/arxiv_2607_09671/KelvinLift.lean) | Kelvin lift $q \mapsto \sum_k \|\mathbf{x}\|^{2(n-k)} q_k$, direct sum, $\Phi_V$ & kernel characterization | Sections 2, 3.1, `thm:main` |
| [TrinomialExpansion.lean](Papers/arxiv_2607_09671/TrinomialExpansion.lean) | Kernel polynomial $K$, trinomial & inner-product expansions, `halvesMultinomial` | Section 3.2 (`eq:trinomial`) |
| [KernelMatrix.lean](Papers/arxiv_2607_09671/KernelMatrix.lean) | Gram blocks $P_b$, $M^{(k)}$, universal matrix $M$, block structure & $\det M$ | Sections 3.3, 3.4 |
| [KernelFactorisation.lean](Papers/arxiv_2607_09671/KernelFactorisation.lean) | Bilinear expansion of $K$, factorisation $D^{(n)} = \Phi_V M \Phi_V^T$, uniqueness of $M$ | Section 3.2 (`lem:factorisation`) |
| [BlockPositivity.lean](Papers/arxiv_2607_09671/BlockPositivity.lean) | Weighted Gram lemma, $(-1)^k M^{(k)} \succ 0$, invertibility of $M$, $d=1$ determinant | Section 3.4 |
| [RankIdentity.lean](Papers/arxiv_2607_09671/RankIdentity.lean) | Dimension identities, $\mathrm{im}\,D^{(n)} \subseteq \mathrm{ev}_X(V)$, Loewner lower bound, `thm:main` | Sections 1–2, 3.2, 3.4, 3.5 |
| [GenericRank.lean](Papers/arxiv_2607_09671/GenericRank.lean) | Inductive full-rank point selection, minor polynomials, measure-zero genericity, planar witnesses | Section 3.5 (`rem:geometric`) |
| [../arxiv-2607.09671.lean](Papers/arxiv_2607_09671/) | Umbrella module re-exporting all submodules | Sections 1–3 |

## Selected Main Declarations

* **Kernel factorisation (`lem:factorisation`, `eq:M-block`, `eq:det-M`)**:
  * `Papers.arxiv_2607_09671.edmHadamardPow_eq_evalMatrix_mul_kernelMatrix`
  * `Papers.arxiv_2607_09671.edmHadamardPow_exists_factorisation`
  * `Papers.arxiv_2607_09671.kernelMatrix_eq_fromBlocks`
  * `Papers.arxiv_2607_09671.det_kernelMatrix`
* **Weighted Gram positivity and nonsingularity (`lem:gram`, `lem:block-positive`)**:
  * `Papers.arxiv_2607_09671.weightedGram_posSemidef_of_pos`
  * `Papers.arxiv_2607_09671.negOnePow_smul_blockKernelMatrix_posDef`
  * `Papers.arxiv_2607_09671.negOnePow_smul_blockKernelMatrix_sub_diag_posSemidef`
  * `Papers.arxiv_2607_09671.det_kernelMatrix_ne_zero`
  * `Papers.arxiv_2607_09671.det_kernelMatrix_one_eq_prod`
* **Rank identity (`thm:main`)**:
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_le`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_eq_iff_no_annihilating`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_lt_iff_exists_annihilating`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_lt_iff_exists_pair_ext`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_lt_iff_exists_pair`
* **Generic full rank and planar witnesses (`rem:geometric`)**:
  * `Papers.arxiv_2607_09671.exists_distinct_rank_edmHadamardPow_eq`
  * `Papers.arxiv_2607_09671.minorPoly_ne_zero`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_lt_subset_iInter_zeroLocus`
  * `Papers.arxiv_2607_09671.volume_rank_edmHadamardPow_lt`
  * `Papers.arxiv_2607_09671.prob_rank_edmHadamardPow_lt`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_fullRankConfig`
  * `Papers.arxiv_2607_09671.rank_edmHadamardPow_cocircularConfig_lt`

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_09671'
lake exe axioms --module 'Papers.arxiv_2607_09671'
```
