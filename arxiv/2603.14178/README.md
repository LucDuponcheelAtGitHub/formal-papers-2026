# Formalization of *A fractional variational problem on a continuous-discrete time scale: coercivity and weak solvability*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed
- **Title**: *A fractional variational problem on a continuous-discrete time scale: coercivity and weak solvability*
- **Source**: `arXiv:2603.14178v2` (2026-11-18, `math.AP`; v1 submitted 2026-11-16), <https://arxiv.org/abs/2603.14178>
- **Root module**: `Papers.arxiv_2603_14178` (`Papers/arxiv_2603_14178.lean`)
- **Namespace**: `Papers.arxiv_2603_14178`

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, remarks, and explicit Section 5 benchmarks/examples from
Sections 2–5 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed,
*A fractional variational problem on a continuous-discrete time scale: coercivity and weak
solvability* (`arXiv:2603.14178v2`). All declarations are formulated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`MeasureTheory.GagliardoH`, `MeasureTheory.Lp`,
`IsCoercive.existsUnique_forall_eq`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

| Module | Paper Section | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2603_14178.HybridDomain` | Section 2.1 | `hybridDiscreteNodes`, `hybridDiscretePhase`, `hybridDomain`, `disjoint_Icc_hybridDiscretePhase`, `one_le_abs_hybridNode_sub`, `abs_hybridNode_sub_le` |
| `Papers.arxiv_2603_14178.HybridMeasure` | Section 2.1 | `hybridMeasure`, `integral_hybridMeasure`, `integral_prod_hybridMeasure`, `hybridL2Equiv`, `unitIntervalMean`, `integral_Ioo_abs_sub_sq_eq_unitIntervalMean` |
| `Papers.arxiv_2603_14178.EnergySpace` | Sections 2.1–2.2, 3.1 | `HybridSpace`, `hybridKernel`, `energyCC`, `energyCD`, `energyDD`, `hybridEnergy`, `hybridBilin`, `hybridBilin_decomposition`, `hybridEnergy_decomposition` (Proposition 2.3), `interface_estimate` (Lemma 2.4) |
| `Papers.arxiv_2603_14178.HybridHilbert` | Section 2.1 | `hybridEnergy_nonneg`, `hybridBilin_comm`, `HybridSpace.instInnerProductSpace`, `product_norm_equiv` (Lemma 2.2), `HybridSpace.toProductHilbertCLE`, `HybridSpace.instCompleteSpace` |
| `Papers.arxiv_2603_14178.Coercivity` | Sections 2.2–2.3, Thm. 3.2 | `single_mean_decomposition` (Lemma 2.5), `energyDD_le_eight_sum_oscillation`, `interface_coercivity` (Theorem 2.6), `hybridPoincareConst`, `hybrid_poincare_explicit` & `hybrid_poincare` (Corollary 2.8), `starNormSq_equiv`, `hybridEnergy_add_mul_L2_coercive` |
| `Papers.arxiv_2603_14178.Variational` | Section 3 | `hybridFunctional`, `abs_hybridBilin_le_sqrt_energy`, `IsWeakSolution`, `IsMinimizer`, `existsUnique_minimizer` (Theorem 3.2), `isMinimizer_iff_isWeakSolution` (Theorem 3.4), `existsUnique_weakSolution`, `weak_euler_lagrange_split` (Theorem 3.5), `weakSolution_continuous_equation`, `weakSolution_discrete_balance` (Remark 3.6) |
| `Papers.arxiv_2603_14178.NeumannKernel` | Section 4 | `hybridConst`, `hybridMean`, `hybridIntegralCLM`, `meanZeroSubspace`, `energyCC_eq_zero_iff_const`, `hybridEnergy_eq_zero_iff_const` & `hybridEnergy_eq_zero_iff_ae_const` (Lemma 4.1) |
| `Papers.arxiv_2603_14178.NeumannPoincare` | Section 4 | `global_poincare_interface_discrete`, `global_poincare` & `global_poincare_meanZero` (Theorem 4.2), `isClosed_meanZeroSubspace`, `instCompleteSpaceMeanZeroSubspace`, `meanZero_norm_sq_equiv` (Corollary 4.3) |
| `Papers.arxiv_2603_14178.Neumann` | Sections 4, 5.5 | `HasZeroMean`, `IsNeumannWeakSolution`, `neumannFunctional`, `neumannFunctional_not_bddBelow`, `neumann_existsUnique_meanZero`, `neumann_exists_iff_hasZeroMean` & `neumann_apriori_bounds` (Theorem 4.4), `tendsto_weakSolution_neumann` & `weakSolution_uniform_bound_of_hasZeroMean` (Proposition 4.6), `hybridMean_weakSolution_const_one` (§5.5), `nonvacuity_neumann_compatible_data` |
| `Papers.arxiv_2603_14178.HybridTimeScaleSetup` | Section 5.1 | `timeScaleDomain`, `mkTimeScaleElement`, `timeScaleEnergy`, `hybridEnergy_eq_timeScaleEnergy`, `timeScaleSource`, `timeScaleFunctional`, `example_existsUnique_minimizer`, `timeScaleBilin` |
| `Papers.arxiv_2603_14178.HybridTimeScaleExample` | Section 5.1 | `example_minimizer_iff_weak`, `example_weak_iff_splitting`, `integral_timeScaleSource`, `example_neumann_compatibility_iff` |
| `Papers.arxiv_2603_14178.HybridTimeScaleGalerkin` | Section 5.2 | `affineGagliardoH`, `reducedGalerkinParamMap`, `reducedGalerkinSubspace`, `finrank_reducedGalerkinSubspace`, `existsUnique_reducedGalerkin_minimizer` |
| `Papers.arxiv_2603_14178.HybridTimeScaleWitnesses` | Sections 5.1–5.2 | `nonvacuity_constant_equilibrium`, `nonvacuity_nonconstant_hybrid_energy_pos` |
| `Papers.arxiv_2603_14178.Benchmark` | Section 5.2 | `affine_energy_benchmark_integral` & `gagliardoSeminormSq_id_Ioo_benchmark` (Eq. (5.6)) |
| `Papers.arxiv_2603_14178.DecoupledNeumann` | Sections 4, 5.4 | `decoupledEnergy`, `decoupledBilin`, `decoupledKernelParamMap`, `decoupledKernel`, `finrank_decoupledKernel`, `decoupledEnergy_eq_zero_iff`, `IsDecoupledNeumannWeakSolution`, `decoupledNeumann_exists_iff` (Remark 4.5, Proposition 5.1(ii)) |
| `Papers.arxiv_2603_14178.Ablation` | Section 5.4 | `hybridOscillationSq`, `noDD_coercivity`, `ablation_decoupled_kernel`, `noCC_controls_L2_deviation`, `sinGagliardoH`, `sinHybrid`, `tendsto_gagliardoSeminormSq_sinGagliardoH`, `not_noCC_coercive_oscillation` (Proposition 5.1) |

## Formalization Notes

1. **Off-diagonal fractional kernel (`A_non_local_transmission.tex:130–137`, `arXiv:2603.14178v2`).**
   On $\mathbb{T} = [0, 1] \cup \{2, \dots, N+1\}$, the measure $\mu$ has atomic mass $1$ at each discrete node $k \in \{2, \dots, N+1\}$, so diagonal points $(k, k) \in \mathbb{T} \times \mathbb{T}$ have positive product measure $\mu \otimes \mu(\{(k, k)\}) = 1$. Defining `hybridKernel` (`Papers/arxiv_2603_14178/EnergySpace.lean`) to vanish on the diagonal $\{x = y\}$ and equal $|x - y|^{-(1 + 2\alpha)}$ for $x \neq y$ ensures `hybridEnergy` and `hybridBilin` represent the off-diagonal integral $\iint_{x \neq y}$ directly without division by zero on diagonal atoms.
2. **Resolution of the Theorem 2.6 constant slip in `arXiv:2603.14178v2` (`A_non_local_transmission.tex:368`).**
   `arXiv:2603.14178v2` corrects an earlier `v1` constant slip in the proof of Theorem 2.6 (interface coercivity) by using the sharp factor `8` in $\mathcal{E}_{\mathrm{dd}}(a) \le 8 \left(\sum_{m=1}^{N-1} m^{-(1+2\alpha)}\right) \sum_{k=2}^{N+1} |a_k - \bar v|^2$ (`Papers.arxiv_2603_14178.energyDD_le_eight_sum_oscillation` in `Papers/arxiv_2603_14178/Coercivity.lean`), so Theorem 2.6 and all downstream results hold unconditionally as stated.

## Source & Attribution

- **Title**: *A fractional variational problem on a continuous-discrete time scale: coercivity and weak solvability*
- **Authors / Creators**: Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed
- **Source Identifier**: `arXiv:2603.14178v2` (<https://arxiv.org/abs/2603.14178>)
- **Retained Copyright Notice**: Copyright © 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided in CC BY 4.0 §5, the source material is licensed as-is without warranties of any kind.
- **Adaptation Notice**: This directory is an AI-generated Lean 4 formalization adapted from `arXiv:2603.14178v2` by translating the definitions, theorem statements, and proofs into Lean 4.
- **Non-Endorsement**: Neither the original authors nor arXiv endorse this adaptation.
