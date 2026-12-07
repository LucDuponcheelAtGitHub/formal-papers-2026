# Failure of the Gibbs Inequality for Continuous Potentials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arantha Ranu, *Failure of the Gibbs inequality for continuous potentials* (`arXiv:2601.19058`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Failure of the Gibbs inequality for continuous potentials*
- **Author(s)**: Arantha Ranu
- **Copyright**: Copyright © 2026 Arantha Ranu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19058 (`arXiv:2601.19058v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, and theorem in `arXiv:2601.19058` is formalized inside `namespace Papers.arxiv_2601_19058` and re-exported via `Papers/arxiv_2601_19058.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Definition 1.1**: A potential $\psi$ satisfies the very weak Gibbs inequality (`SatisfiesVeryWeakGibbs`) with respect to $\eta$ at $z$ if $\eta([z_0 \dots z_{n-1}]_\Lambda) / e^{-n P(\psi) + S_n\psi(z)}$ lies in $(C(z,\varepsilon)^{-1} e^{-n\varepsilon}, C(z,\varepsilon) e^{n\varepsilon})$ for all $n$.
- **Theorem 1.1**: Every ergodic equilibrium state $\eta$ of a continuous potential $\psi$ on any nonempty two-sided (`ae_satisfiesVeryWeakGibbs`) or one-sided (`ae_satisfiesVeryWeakGibbs_oneSided`) shift space over a finite discrete alphabet satisfies the very weak Gibbs inequality $\eta$-almost everywhere.
- **Theorem 1.2**: There exists a continuous potential $\psi : Z \to \mathbb{R}$ on the two-sided full shift $(Z, \sigma)$ admitting a unique equilibrium state $\mu = \Phi_* \nu$ and a fixed point $o = \overline{\beta}$ with $\mu([o_0 \dots o_{n-1}]_Z) / e^{-n P(\psi) + S_n\psi(o)} > (e/2)^n$ for all $n \ge 5$, violating the very weak Gibbs inequality at $o$ (`exists_continuous_potential_unique_equilibrium_violating_veryWeakGibbs`).
- **Theorems 2.3–2.4**: The weak Birkhoff ergodic theorem (`weak_birkhoff_ergodic`) for $f \in L^1(\eta)$ on any ergodic probability-preserving system, and the weak Shannon–McMillan–Breiman theorem (`weak_shannon_mcmillan_breiman`, `weak_shannon_mcmillan_breiman_subshift`, `weak_shannon_mcmillan_breiman_oneSided`).
- **Theorem 3.3 & Theorem 4.3**: Exact trichotomy classification of the compact subshift $Y = \overline{\Phi(X)} \subset Z$ (`mem_subshiftY_trichotomy`) and classification of all ergodic invariant probability measures supported on $Y$ as $\{\mu, \delta_{\overline{\beta}}\}$ (`ergodic_measures_on_subshiftY`).
- **Theorem 5.5 & Theorem 5.8**: Computation of the topological pressure $P(\psi) = -2\mu([\beta]_Z)$ (`topologicalPressure_potentialPsi`), existence of the equilibrium state $\mu = \Phi_* \nu$ (`isEquilibriumState_mu_potentialPsi`), and uniqueness of $\mu$ among all equilibrium states of $\psi$ (`unique_equilibriumState_potentialPsi`).

## Module Structure

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2601_19058/Odometer.lean` | §2 | `OdometerSpace`, `odometerMap`, `odometerMeasure`, `isUniquelyErgodic_odometerMap`, `ergodic_odometerMap` |
| `Papers/arxiv_2601_19058/OdometerEntropy.lean` | §2 | `kolmogorovSinaiEntropy_odometerMap_eq_zero` ($h_\nu(T) = 0$) |
| `Papers/arxiv_2601_19058/OdometerSetA.lean` | §3–§5, Lemma 5.2 | `odometerBlock`, `odometerTarget`, `odometerApprox`, `odometerError`, `odometerShell`, `odometerTarget_measure_bounds` ($\frac{5}{32} \le \nu(A) \le \frac{6}{32}$), `card_filter_iterate_mem_odometerShell_ge` |
| `Papers/arxiv_2601_19058/SubshiftY.lean` | §3–§4, Lemma 5.2 | `FullShiftSpace`, `fullShiftMap`, `codingMap`, `subshiftY`, `pushforwardMeasure`, `kolmogorovSinaiEntropy_fullShiftMap_pushforwardMeasure`, `pushforwardMeasure_cyl_beta_bounds` |
| `Papers/arxiv_2601_19058/SubshiftYProperties.lean` | §3 & §5, Lemmas 3.1–3.2, Thm 3.3, Lemma 5.1 | `exists_shift_mem_cyl_alpha_beta_pow`, `mem_range_codingMap_of_no_beta_tails`, `mem_subshiftY_trichotomy`, `subshiftLanguage`, `card_subshiftLanguage_le` ($|\mathcal{L}_d(Y)| \le 2(d + 1)^3$) |
| `Papers/arxiv_2601_19058/GenericPoints.lean` | §4 | `IsForwardBackwardGeneric`, `exists_isForwardBackwardGeneric_of_ergodic` |
| `Papers/arxiv_2601_19058/GenericAndErrorSet.lean` | §4, Lemmas 4.1–4.2 | `mem_range_codingMap_of_generic_ne_dirac`, `liminf_birkhoffAverage_errorSet_le` |
| `Papers/arxiv_2601_19058/ErgodicMeasuresY.lean` | §4, Theorem 4.3 | `odometerMeasure_target_sdiff_approx_le`, `ergodic_measures_on_subshiftY` |
| `Papers/arxiv_2601_19058/SubshiftEntropy.lean` | §1–§2 & §6 | `subshiftPrefixCyl`, `subshiftZeroPartition`, `kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy`, `kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy`, `kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy` |
| `Papers/arxiv_2601_19058/VariationalAndGibbs.lean` | §1–§2 & §6, Def 1.1, Thms 2.3–2.4, Thm 1.1 | `SatisfiesVeryWeakGibbs`, `weak_birkhoff_ergodic`, `weak_shannon_mcmillan_breiman`, `weak_shannon_mcmillan_breiman_subshift`, `weak_shannon_mcmillan_breiman_oneSided`, `ae_satisfiesVeryWeakGibbs`, `ae_satisfiesVeryWeakGibbs_oneSided` |
| `Papers/arxiv_2601_19058/PressureAndLemmas.lean` | §5, Lemmas 5.6–5.7 | `measureFreeEnergy_le_topologicalPressure_fullShift`, `topologicalPressure_fullShift_le_of_cylinder_sum_le`, `exists_nat_lt_inv_mul_log_sum_cyl`, `exists_frequent_word_cylinders` |
| `Papers/arxiv_2601_19058/PotentialAndBounds.lean` | §5, Lemmas 5.3–5.4 | `potentialPsi0`, `distIndexSubshiftY`, `potentialPsi1`, `potentialPsi`, `continuous_potentialPsi`, `integral_potentialPsi_pushforwardMeasure`, `birkhoffSum_potentialPsi0_le`, `decomposedPartitionSum`, `decomposedPartitionSum_le` |
| `Papers/arxiv_2601_19058/GreedyDecomposition.lean` | §5, Thms 5.5 & 5.8 | `not_mem_subshiftLanguage_false_true_false`, `sentinelConfig`, `greedyMaxLen`, `greedyStart`, `greedyNumPieces`, `greedyPieceLen`, `greedyPieceWord`, `birkhoffSum_potentialPsi_sentinelConfig_le`, `sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le` |
| `Papers/arxiv_2601_19058/EquilibriumAndMain.lean` | §1 & §5, Thms 5.5, 5.8, 1.2 | `topologicalPressure_potentialPsi`, `isEquilibriumState_mu_potentialPsi`, `unique_ergodic_equilibriumState_potentialPsi`, `unique_equilibriumState_potentialPsi`, `pushforwardMeasure_cyl_allBeta_gt_inv_two_pow`, `gibbs_ratio_allBeta_gt`, `exists_continuous_potential_unique_equilibrium_violating_veryWeakGibbs` |
| `Papers/arxiv_2601_19058.lean` | Top-level export | Re-exports all 14 modules above |

## Formalization Notes

- **Theorem 2.1 (Shannon–McMillan–Breiman)**: Formalized via `MeasureTheory.Ergodic.ae_tendsto_infoFun_dynamicalRefinement_div` for finite measurable partitions (`Finpartition`), matching the finite-partition setting used throughout the paper.
- **Lemma 3.2**: Retains the right-tail hypothesis `_hnot_right` for signature parity with the paper; the left-tail condition alone implies membership in `Set.range codingMap`.
- **Lemma 5.3**: Proves the sharper bound $-2\mu([\beta]_Z)d + 4 + 2\log_2 d$ (matching the proof in the paper, which improves the constant $+6$ in its statement).
- **Lemma 5.7**: Generalizes the paper statement by removing the unused hypotheses $\eta(Y) = 0$ and $w \notin \mathcal{L}(Y)$ and handling the empty word $w = []$.
