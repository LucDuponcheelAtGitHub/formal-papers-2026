# Sampling Discretization of the Uniform Norm for Hyperbolic-Cross Trigonometric Polynomials (`arXiv:2610.07679`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials*
- **Author(s)**: Feng Dai, Andriy Prymak
- **Copyright**: Copyright © 2026 Feng Dai, Andriy Prymak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07679v1 (`arXiv:2610.07679v1`); arXiv math.NA (2026) (`Uniform_discretization_version2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint (`Uniform_discretization_version2.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs of `Uniform_discretization_version2.tex` (`arXiv:2610.07679v1`). All declarations live strictly in `namespace Papers.arxiv_2610_07679` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (such as `AddCircle (2 * Real.pi)` for the $1$-torus $\mathbb{T}$, normalized Haar probability measure `MeasureTheory.addHaarMeasure`, Fourier monomials `_root_.fourier`, `AddCircle.trigPolySubspace`, `AddCircle.valleePoussinKernel`, and `ProbabilityTheory.iIndepFun`). Every formalized result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Inventory

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2610_07679.lean` | Umbrella module re-exporting all 10 submodules. |
| `Papers/arxiv_2610_07679/Defs.lean` | Canonical torus `Torus d`, Haar measure `haarTorus d`, trigonometric monomials, `hcTrigPolySpace N d` ($\mathcal{T}(N, d)$), `card_hyperbolicCross_le`, `log_pow_le_const_mul_rpow`, `supNormOn`, `IsNormingSet`, `haarProdMeasure`. |
| `Papers/arxiv_2610_07679/CommutingProjections.lean` | Finite uniform space `uniformMeasure`, `RegularPartition`, conditional expectation operators `condExpOp`, `sumPartitionSpace`, joint orthogonal decomposition, annihilating polynomial `annihPoly` (Lemma 6.2), reproducing kernel and leverage bounds (Lemma 6.3). |
| `Papers/arxiv_2610_07679/SamplingOperators.lean` | 1D de la Vallée Poussin sampling operator `samplingOp` on $4n$-point equispaced grid `samplingGrid` with stability constant $A = 3$, and coordinatewise tensor products `tensorOp` / `tensorProdOp` (Section 2). |
| `Papers/arxiv_2610_07679/DimensionObstruction.lean` | Positive test polynomial $\prod_{j=1}^d \cos^2(x_j / 2)$, Gaussian decay, Haar superlevel bound, and exponential norming-constant obstruction for $\mathcal{T}(1, d)$ (Theorem 4.1, Section 4). |
| `Papers/arxiv_2610_07679/TransferPrinciple.lean` | Remez superlevel measure bound (Lemma 5.3), Nikolskii inequality, deterministic-to-random transfer (Theorem 5.1), `minRandomSampleSize`, and probability amplification (Lemma 8.3). |
| `Papers/arxiv_2610_07679/DyadicDecomp.lean` | Dyadic partitions $\mathcal{D}_{\mathbf{n}}$ of $\mathbb{T}^d$, dyadic de la Vallée Poussin decomposition $\Psi_{\mathbf{n}}$ with stability $A = 6$ (Lemma 7.1), cellwise oscillation (Lemma 7.2), active simplex `activeSimplex` and boundary `simplexBoundary` (Lemmas 7.3–7.4). |
| `Papers/arxiv_2610_07679/AbstractRandomNorming.lean` | Matrix Chernoff empirical $L^2$ frame bound (Lemma 6.4), cell hitting (Lemma 6.5), empirical conditional expectation bounds (Lemmas 6.6–6.8), and `abstract_random_norming` / `abstract_random_norming_iid` (Theorem 6.1). |
| `Papers/arxiv_2610_07679/DeterministicNorming.lean` | Smolyak combination identity (Lemma 3.1), geometric scales `hcGeomScale`, explicit norming set `hcExplicitNormingSet`, and `deterministic_norming_hc` (Theorem 1.1, Section 3). |
| `Papers/arxiv_2610_07679/MacroPartitions.lean` | Fine dyadic grid $\Omega = \mathcal{D}_{\mathbf{L}}$, projection `gridProj`, $\mathcal{G}$-coarse partitions, isometric correspondence (Section 8, Eq. (8.1)), macro-partitions (Lemma 8.1), sum space `macroSumSpace`, padded tuple `macroPartitionTuple`, and `exists_mem_macroSumSpace_norm_sub_le` (Lemma 8.2). |
| `Papers/arxiv_2610_07679/RandomDiscretization.lean` | Preliminary $N^{2 + \varepsilon}$ bound (Corollary 5.2), hyperbolic-cross Remez remark (Section 5, Eq. (5.3)), optimal random-sampling theorem (`minRandomSampleSize_hc_le`, `random_norming_hc`, `prob_random_norming_hc`, Theorem 1.2, Section 8.3), and non-vacuity checks. |

## Paper-to-Lean Correspondence

| Paper Location | Paper Statement | Lean Declarations |
| --- | --- | --- |
| Sec. 1, Sec. 3 | Theorem 1.1: explicit deterministic norming set $W_{d,\varepsilon}(N)$ with $\|f\|_\infty \le (C_2(1 + \varepsilon^{-1}))^{d-1}\|f\|_W$ and $\|W\| \le (C_1(1 + \varepsilon^{-1}))^{d-1} N^{1+\varepsilon}$ ($C_1 = 1152$, $C_2 = 54e$) | `deterministic_norming_hc`, `exists_deterministic_norming_hc`, `card_hcExplicitNormingSet_le`, `isNormingSet_hcExplicitNormingSet` |
| Sec. 1, Sec. 8.3 | Theorem 1.2: random sampling norming with $m \ge C(d,\varepsilon)\log(2/\eta) N^{1+\varepsilon}$ and $B_{d,\varepsilon} \le \exp(C_d \varepsilon^{-d})$ | `minRandomSampleSize_hc_le`, `random_norming_hc`, `prob_random_norming_hc` |
| Sec. 2 | Sampling operators $V_n$, stability $A = 3$, and tensor-product reproduction | `samplingOp`, `samplingOp_reproduce`, `samplingOp_mem_trigPolySubspace`, `norm_samplingOp_le_three`, `tendsto_samplingOp`, `tensorProdOp_samplingOp_reproduce`, `norm_tensorProdOp_samplingOp_le` |
| Sec. 3 | Lemma 3.1: Smolyak combination identity | `smolyak_combination_identity` |
| Sec. 4 | Theorem 4.1 & Intro lower bounds: lower bound for $\mathcal{T}(1, d)$ and exponential growth of $B$ | `cosSqTestPoly`, `haarTorus_cosSqSuperlevel_le`, `card_normingSet_hcOne_ge`, `log_normingConst_ge_of_card_le`, `exists_exp_growth_of_poly_card_bound` |
| Sec. 5 | Theorem 5.1: deterministic-to-random transfer principle | `exists_finset_net_unitBall`, `prob_randomNorming_of_deterministic`, `minRandomSampleSize_le_of_deterministic` |
| Sec. 5 | Corollary 5.2: preliminary $N^{2+\varepsilon}(1 + \log(1/\eta))$ bound | `minRandomSampleSize_le_poly_two_add_eps` |
| Sec. 5 | Lemma 5.3, Nikolskii remark, and hyperbolic-cross Remez remark | `haarTorus_superlevelSet_ge`, `norm_le_nikolskii_of_isNormingSet`, `haarTorus_superlevelSet_hc_ge` |
| Sec. 6.1–6.2 | Theorem 6.1: abstract random norming for commuting regular partitions | `normingConst_le_exp`, `abstract_random_norming`, `abstract_random_norming_iid` |
| Sec. 6.3 | Lemma 6.2 & Lemma 6.3 | `aeval_annihPoly_avgCondExpOp_eq_zero`, `sum_abs_coeff_annihPoly`, `sum_abs_coeff_quotPoly_le`, `reproducingKernel_diag_le`, `finrank_sumPartitionSpace_le`, `unifNorm_le_sqrt_mul_l2Norm` |
| Sec. 6.3 | Matrix Chernoff (Lemma 6.4), cell hitting (Lemma 6.5), and empirical bounds (Lemmas 6.6–6.8) | `prob_frameEvent_ge`, `norm_empInner_sub_l2Inner_le`, `exists_mem_cell_of_frameEvent`, `l2Norm_empAvgCondExpOp_sub_avgCondExpOp_le`, `unifNorm_aeval_annihPoly_empAvgCondExpOp_le`, `unifNorm_pow_aeval_annihPoly_empAvgCondExpOp_le` |
| Sec. 7 | Dyadic de la Vallée Poussin decomposition (Lemma 7.1), cellwise oscillation (Lemma 7.2), active simplex (Lemmas 7.3–7.4) | `sum_dyadicPsi_eq`, `norm_dyadicPsi_le`, `norm_deriv_dyadicPsi_le`, `norm_dyadicPsi_sub_le_of_same_box`, `sum_lt_of_inter_hyperbolicCross_nonempty`, `sum_activeSimplex_dyadicPsi_eq`, `exists_mem_simplexBoundary_ge` |
| Sec. 8.1–8.2 | Fine grid correspondence (Eq. (8.1)), macro-partitions (Lemma 8.1), approximation transfer (Lemma 8.2), amplification (Lemma 8.3) | `gridProj`, `measurePreserving_gridProj`, `integral_norm_sq_comp_gridProj`, `condExpOp_dyadicPartition_comm`, `card_retainedMacroIndices_le`, `condExpOp_macroPartition_comm`, `exists_retainedMacroIndex_ge`, `card_cells_macroPartition_le`, `card_cells_macroPartition_le_rpow`, `exists_mem_macroSumSpace_norm_sub_le`, `minRandomSampleSize_amplify` |

## Formalization Notes

Target source: `Uniform_discretization_version2.tex` (`arXiv:2610.07679v1`).

- **Implicit bounded-operator convention in Lemma 3.1 (`smolyak_combination_identity`)**: The source text states Lemma 3.1 for linear operators $P_j : C(\mathbb{T}) \to C(\mathbb{T})$. In Lean, `smolyak_combination_identity` makes explicit the standard analytical convention that each $P_j$ is continuous linear (`C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)`), which ensures that the coordinatewise tensor extensions $P_{\nu_i}^{(i)}$ map $C(\mathbb{T}^d, \mathbb{C})$ into $C(\mathbb{T}^d, \mathbb{C})$ and commute. The formalization also generalizes the dimension hypothesis $d \ge 2$ to $d \ge 1$.
