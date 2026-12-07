# Formalization of `arXiv:2601.20399v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, and convergence theorems in:

**Paper:** *Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed Noise*
**Authors:** Gaku Omiya, Pierre-Louis Poirion, Akiko Takeda
**Source:** [https://arxiv.org/abs/2601.20399](https://arxiv.org/abs/2601.20399) (`arXiv:2601.20399v2`)

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed Noise*
- **Author(s)**: Gaku Omiya, Pierre-Louis Poirion, Akiko Takeda
- **Copyright**: Copyright © 2026 Gaku Omiya, Pierre-Louis Poirion, Akiko Takeda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20399 (`arXiv:2601.20399v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate propositions/lemmas, and main convergence theorems for **RS-SGD**, **RS-NSGD**, and **RS-NGD** from `arxiv.tex` (`arXiv:2601.20399v2`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope boundary**: Informal asymptotic complexity remarks ($\mathcal{O}/\tilde{\mathcal{O}}$ discussions) and empirical experiments/plots (synthetic quadratic runs and Penn Treebank / WikiText-2 character-level GRU language-modeling benchmarks) are not formalized as standalone theorems, although the synthetic spectrum effective-rank identity (`effRank_synthSpectrumMatrix`) and an intended-domain joint convergence benchmark (`exists_joint_convergence_benchmark`) are formalized.

## Module Map

- `Papers/arxiv_2601_20399.lean`: root umbrella importing all eight component modules.
- `Papers/arxiv_2601_20399/Defs.lean`: problem assumptions (`FStar`, `deltaZero`, `HasMatrixSmoothness`, `IsUnbiasedGrad`, `IsNormSubgaussian`, `HasSubgaussianGrad`, `HasBoundedVarianceGrad`, `HasBoundedMomentGrad`), assumption inclusions, `lem_init_grad_bound`, effective rank (`effRank`, `ellParam`) and bounds, Algorithm 1 iterates (`rsIter`, `rsSGDPhi`, `rsNSGDPhi`, `rsNGDIter`), `haarProjectionMatrix`, `haarSubspaceMeasure`, constants (`tauConst`, `muConst`, `alphaConst`, `minibatchSize`), joint probability-space construction (`exists_iid_haar_and_samples`), and quadratic non-vacuity (`exists_nondegenerate_quadratic_problem`).
- `Papers/arxiv_2601_20399/SubgaussianMinibatch.lean`: `(1/2)`-net covering bound (`exists_half_net_card_le`), norm/directional-MGF equivalences (`lem_norm_to_mgf`, `lem_mgf_to_norm`), and independent minibatch sub-Gaussian concentration (`prop_minibatch`, `lem_subgauss_minibatch`).
- `Papers/arxiv_2601_20399/HaarProjection.lean`: Wendel's Gamma inequalities (`wendel_gamma_add_le`, `wendel_lower_le_gamma_add`, `wendel_half_bounds`, `inv_sqrt_two_le_tauConst`), Haar properties (i)–(iv), Beta law (`hasLaw_scaled_norm_sq_haarProjection`), alignment identity (`prop_tau`), and `1 / 12 ≤ muConst d r ≤ 1`.
- `Papers/arxiv_2601_20399/HaarQuadratic.lean`: normalized subspace direction `rsNSGDDir`, second-order Haar quadratic expectation (`prop_secondterm`, `prop_secondterm_self`), `haarSubspaceMeasure` transfer API, and sequential prefix-disintegration / martingale concentration (`measureReal_sum_ge_le_exp_neg_of_step_mgf`, `measureReal_sum_centered_le_of_step_mem_Icc`).
- `Papers/arxiv_2601_20399/SubspaceSGD.lean`: sequential Haar Chernoff bound (`lem_martingale_cher`) and high-probability RS-SGD convergence (`app_thm_main_highprob`, `thm_main_highprob`).
- `Papers/arxiv_2601_20399/SubspaceNSGDExpectation.lean`: `p`-BCM minibatch deviation bound via Rademacher symmetrization (`integral_norm_minibatch_sub_le_of_pBCM`), conditional alignment (`integral_inner_rsNSGDDir_minibatch_ge`), iterate gradient growth (`norm_gradF_rsIter_rsNSGDPhi_le`), and in-expectation RS-NSGD convergence (`thm_Lsmooth_rsnsgd`).
- `Papers/arxiv_2601_20399/SubspaceNGD.lean`: deterministic-gradient RS-NGD convergence in expectation (`thm_rngd_exp`) and with high probability (`thm_rngd_hp`).
- `Papers/arxiv_2601_20399/SubspaceNSGDHighProb.lean`: high-probability RS-NSGD convergence (`thm_high_minibatch_rsnsgd`, `app_thm_high_minibatch_rsnsgd`), synthetic diagonal spectrum effective-rank identity (`synthSpectrumMatrix`, `effRank_synthSpectrumMatrix`), and cross-method joint non-vacuity (`exists_rsnsgd_convergence_benchmark`, `exists_joint_convergence_benchmark`).
