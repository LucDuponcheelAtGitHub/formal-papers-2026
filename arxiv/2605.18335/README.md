# Formalization of `arXiv:2605.18335`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nader H. Bshouty, *A Note on Second-Order Expected
Maximum-Load Bounds for Binary Linear Hashing* (`arXiv:2605.18335v1`).

## Source & Attribution

- **Title**: *A Note on Second-Order Expected Maximum-Load Bounds for Binary Linear Hashing*
- **Author(s)**: Nader H. Bshouty
- **Copyright**: Copyright © 2026 Nader H. Bshouty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18335 (`arXiv:2605.18335v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a uniformly random $\mathbb{F}_2$-linear hash map $h : \mathbb{F}_2^u \to \mathbb{F}_2^\ell$
and a key set $S \subseteq \mathbb{F}_2^u$, this package formalizes all 19 core statements
(Lemmas 1, 6, 7, 8, 10, 13; Propositions 4, 9, 18, 19; Theorems 2, 11, 14, 20; Corollaries 3, 12,
15, 21, 22) together with the auxiliary remarks (Remarks 5 and 16; Remark 17 is a comparison
comment) from the source preprint (`arXiv:2605.18335v1`):

1. **Fixed-bucket upper and lower bounds**: independent-tuple counting over $\mathbb{F}_2^d$,
   general ($m$ keys, $n = 2^\ell$ bins) and balanced ($m = 2^\ell$) fixed-bucket tails, dyadic
   forms with Euler constant $\gamma = \prod_{j=1}^\infty (1 - 2^{-j})$, zero-key remarks, union
   bound over all $2^\ell$ bins, and matching subspace lower bounds via the Fulman–Goldstein rank
   distribution.
2. **Exponential-potential evolution and strengthened quadratic tail**: partial subspace flags
   $V_0 \le \cdots \le V_k = \ker H$, one-step truncated-quadratic estimate
   $F(u) = \min(1, 48 u^2)$, strengthened JKZ quadratic potential tail lemma on arbitrary
   probability spaces using Mathlib's `MeasureTheory.condExp`, deterministic growth and conditional
   expectation bounds for $\Phi_i$, and the heavy-bin potential lower bound.
3. **Base-optimized maximum-load tails and second-order expectation bounds**: surjective and
   unconditional tails in both balanced ($m = 2^\ell$) and general ($m$ keys, $n = 2^\ell$ bins)
   regimes, existence and uniqueness of the fully independent scale $t(m, n)$ solving
   $t \ln(t / (e \lambda)) = \ln n$, tail comparison against $t(m, n)$, the second-order balanced
   expectation bound $\mathbb{E}[\mathsf{M}(S, h)] \le (1 + (1 + o(1)) \frac{\ln\ln \ell}{\ln \ell})
   \frac{\ell}{\log_2 \ell}$ (and its equivalent base-2 $n = 2^\ell$ form), and the $(1 + o(1)) t$
   expectation bound in the sparse large-load regime $t / \lambda \to \infty$.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2605_18335` and are re-exported by
`Papers/arxiv_2605_18335.lean`.

| Paper Item | Source (`main.tex`) | Module | Lean Declaration |
| :--- | :--- | :--- | :--- |
| Lemma 1 (`lem:independent-tuples`) | L399–419 | `FixedBucket` | `Papers.arxiv_2605_18335.card_independent_tuples_ge` |
| Theorem 2 (`thm:fixed-bucket`) | L421–516 | `FixedBucket` | `Papers.arxiv_2605_18335.fixed_bucket_tail` |
| Corollary 3 (`cor:dyadic-fixed-bucket`) | L525–550 | `FixedBucket` | `Papers.arxiv_2605_18335.dyadic_fixed_bucket_tail` |
| Proposition 4 (`prop:fixed-bucket-sharpness`) | L558–655 | `FixedBucket` | `Papers.arxiv_2605_18335.fixed_bucket_sharpness` |
| Remark 5 (union bound over $2^\ell$ buckets) | L657–676 | `FixedBucket` | `Papers.arxiv_2605_18335.maxLoad_union_bound` |
| Lemma 6 (`lem:potential-evolution`) | L743–756, L1524–1712 | `Potential` | `Papers.arxiv_2605_18335.potential_evolution_growth`, `Papers.arxiv_2605_18335.potential_evolution_condExp` |
| Lemma 7 (`lem:quadratic-tail`) | L763–784, L1713–1952 | `Potential` | `Papers.arxiv_2605_18335.quadratic_potential_tail` |
| Lemma 8 (`lem:heavy-bin-potential`) | L794–818 | `Potential` | `Papers.arxiv_2605_18335.heavy_bin_potential` |
| Proposition 9 (`prop:surjective`) | L851–976 | `MaxLoad` | `Papers.arxiv_2605_18335.surjective_maxLoad_tail` |
| Lemma 10 (`lem:rank-deficiency`) | L985–1018 | `FiniteFieldCounting` | `Papers.arxiv_2605_18335.prob_not_surjective_le` |
| Theorem 11 (`thm:main`) | L1020–1134 | `MaxLoad` | `Papers.arxiv_2605_18335.maxLoad_tail`, `Papers.arxiv_2605_18335.maxLoad_tail_log2` |
| Corollary 12 (`cor:expectation`) | L1142–1310 | `MaxLoad` | `Papers.arxiv_2605_18335.expected_maxLoad_second_order`, `Papers.arxiv_2605_18335.expected_maxLoad_second_order_log2` |
| Lemma 13 (`lem:one-step-estimate`) | L1721–1851 | `Potential` | `Papers.arxiv_2605_18335.one_step_estimate` |
| Theorem 14 (`thm:fixed-bucket-m-n`) | L1984–2086 | `FixedBucket` | `Papers.arxiv_2605_18335.fixed_bucket_tail_general` |
| Corollary 15 (`cor:dyadic-fixed-bucket-m-n`) | L2094–2124 | `FixedBucket` | `Papers.arxiv_2605_18335.dyadic_fixed_bucket_tail_general` |
| Remark 16 (including the zero vector) | L2126–2132 | `FixedBucket` | `Papers.arxiv_2605_18335.fixed_bucket_tail_with_zero_ne`, `Papers.arxiv_2605_18335.fixed_bucket_tail_with_zero_eq` |
| Proposition 18 (`prop:fixed-bucket-m-n-lower`) | L2148–2273 | `FixedBucket` | `Papers.arxiv_2605_18335.fixed_bucket_lower_bound_general` |
| Proposition 19 (`prop:general-surjective`) | L2308–2426 | `MaxLoad` | `Papers.arxiv_2605_18335.surjective_maxLoad_tail_general` |
| Theorem 20 (`thm:general-tail`) | L2430–2494 | `MaxLoad` | `Papers.arxiv_2605_18335.maxLoad_tail_general` |
| Corollary 21 (`cor:general-comparison`) | L2499–2568 | `MaxLoad` | `Papers.arxiv_2605_18335.existsUnique_pos_indepScale`, `Papers.arxiv_2605_18335.maxLoad_tail_indepScale` |
| Corollary 22 (`cor:general-expectation`) | L2573–2686 | `MaxLoad` | `Papers.arxiv_2605_18335.expected_maxLoad_sparse_quantitative`, `Papers.arxiv_2605_18335.expected_maxLoad_sparse` |

### Supporting Modules & Upstream Reuse

- **`Papers.arxiv_2605_18335.Defs`**: Core definitions (`bucketLoad`, `maxLoad`,
  `uniformLinearMap`, `uniformSurjectiveLinearMap`, `eulerProd`, `SubspaceFlag`, `uniformFlag`,
  `partialLoad`, `subspacePotential`, `potential`).
- **`Papers.arxiv_2605_18335.FiniteFieldCounting`**: Exact counting over $\mathbb{F}_2$
  (`natCard_linearIndependent_tuples`, `natCard_surjective_linearMap`,
  `prob_rank_eq_of_uniformLinearMap`, `uniformSurjectiveLinearMap_map_ker_eq_uniformFlag_map_last`,
  `natCard_flag_suffix`, and Lemma 10 `prob_not_surjective_le`).
- **Upstream `Cslib` & `CslibFrontier` reuse**:
  - `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`)
  - `Cslib.Probability.PMF.uniformOfFintype_map_addHom` (`CslibFrontier.Probability.Uniform`)
  - `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal` (`CslibFrontier.Probability.PMF.Uniform`)
  - `Cslib.Probability.PMF.toOuterMeasure_apply_toReal`, `filter_apply_toReal`,
    `toOuterMeasure_toReal_pos_iff`, `toOuterMeasure_ne_top`, `toOuterMeasure_le_one`
    (`CslibFrontier.Probability.PMF.Event`)
  - `Finset.sq_expect_le_expect_sq` (`CslibFrontier.Foundations.Data.Finset.Expect`)
  - `Real.logb_two_pow` (`CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb`)
- **Non-vacuity witnesses**: `witness_potential_nonvacuous` and `witness_maxLoad_nonvacuous` in
  `Papers.arxiv_2605_18335.MaxLoad` exhibit concrete non-degenerate ground instances
  ($u = 3, \ell = 2, |S| = 4, 0 \notin S$).

## Formalization Notes

- **Axiom profile**: All proofs are complete (`sorry`-free) and rely only on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled numbering alignment**: Because `main.tex` shares a single theorem counter across
  theorems, propositions, lemmas, corollaries, and remarks, all item numbers in this README follow
  the compiled LaTeX numbering (Lemmas 1, 6, 7, 8, 10, 13; Propositions 4, 9, 18, 19; Theorems 2,
  11, 14, 20; Corollaries 3, 12, 15, 21, 22; Remarks 5, 16, 17).
- **Explicit ambient-dimension condition in Proposition 18**: In
  `Papers.arxiv_2605_18335.fixed_bucket_lower_bound_general`, the ambient-dimension condition
  $d + 1 \le N$ (used implicitly in the proof to embed a $d$-dimensional subspace
  $W \le \mathbb{F}_2^N$ together with a vector $v \notin W$) is stated explicitly.
