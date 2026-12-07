# When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2611.21863v1** (`Papers.arxiv_2611_21863`).

## Formalization Notes

Source: Hendrata Dharmawan and Peter Chin, *When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture Model*, [arXiv:2611.21863v1](https://arxiv.org/abs/2611.21863).

None.

## Source & Attribution

- **Title**: *When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture Model*
- **Author(s)**: Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin (Dartmouth College)
- **Copyright**: Copyright © 2026 the authors, retained under Creative Commons Attribution 4.0 International.
- **Source**: [arXiv:2611.21863v1](https://arxiv.org/abs/2611.21863) (`https://arxiv.org/abs/2611.21863`), submitted 2026-11-16 (`math.ST`, `stat.TH`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the original preprint and this adaptation are provided on an "as-is" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2611_21863/`, `Papers/arxiv_2611_21863.lean`, and `README.md` are an AI-generated formalization adapted from `arXiv:2611.21863v1`, translating and proving the theoretical mathematical statements in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or extra axioms.

- **Formalized scope**: Every formalizable theoretical definition, lemma, proposition, theorem, and corollary in Sections 2–5, Appendices A–B, and Appendix F.2 (`app:mstep`), together with the closed-form two-type marginal variance formula in Appendix D (`app:sweep`) and the unboundedness/boundedness results for the marginal log-likelihood in Appendix F.1 (`app:em-code`).
- **Outside the formal scope**: Numerical quadrature tables, Cramér–Rao grids, simulation sweeps, empirical MCMC/EM benchmarks in Sections 6–8 and Appendices C–F.1, and the qualitative heuristic commentary in Remark `rem:ladder` are not formalized.

## Module Correspondence

| Source section / label | Description | Lean module(s) | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (`sec:model`, `eq:model`, `eq:conditional`, `eq:symmetric`) | Two-type G2M2 law and density, `c → 0⁺` hard-membership weak limit, symmetric model, negation & scale equivariance, MGF | [`Model.lean`](Papers/arxiv_2611_21863/Model.lean) | `g2m2Measure`, `g2m2Density`, `hasLaw_g2m2Measure`, `tendsto_g2m2Measure_concentration_nhdsGT_zero`, `symG2M2Measure`, `hasLaw_symG2M2Measure`, `symG2M2Measure_scale`, `mgf_g2m2Measure` |
| Section 3 & Appendix A (`app:ident`, §A.1: `lem:mgf-sym`, `prop:ident-sym`) | Symmetric MGF tail expansion and global identifiability up to `\|s\|` (including `s = 0`) | [`SymIdentifiability.lean`](Papers/arxiv_2611_21863/SymIdentifiability.lean) | `tendsto_log_mgf_symG2M2Measure`, `symG2M2Measure_eq_iff`, `symG2M2Density_eq_iff` |
| Section 3 & Appendix A (`app:ident`, §A.2: `lem:mgf2`) | General two-type `O(z⁻³)` tail expansion of `log M(z)` | [`MGFAsymptotics.lean`](Papers/arxiv_2611_21863/MGFAsymptotics.lean) | `isBigO_log_mgf_g2m2Measure` |
| Section 3 & Appendix A (`app:ident`, §A.2: `prop:ident`) | Strict antitonicity of `a ↦ B(a, b)` and identifiability up to label swap when `(μ₁, σ₁) ≠ (μ₂, σ₂)` | [`Identifiability.lean`](Papers/arxiv_2611_21863/Identifiability.lean) | `strictAntiOn_beta_left`, `g2m2Measure_eq_iff`, `g2m2Density_eq_iff`, `g2m2Measure_eq_concentration_pi` |
| Section 4.1–4.2 & Appendix B (`lem:cumulants`, `prop:range`, `prop:lookalike`) | Cumulants `κ_{2k+1}, κ₂, κ₄`, excess kurtosis bounds `-2 < γ₂ < 3` and boundary `c₀(d)`, 5-cumulant-matching look-alike `G_θ` and `c → 0⁺` limit | [`CumulantsLookalike.lean`](Papers/arxiv_2611_21863/CumulantsLookalike.lean) | `cumulant_symG2M2Measure_odd`, `cumulant_symG2M2Measure_two`, `cumulant_symG2M2Measure_four`, `excessKurtosis_symG2M2Measure_range`, `excessKurtosis_symG2M2Measure_lt_zero_iff`, `regimeBoundary_sub_isBigO_atTop`, `lookalikeMeasure`, `cumulant_lookalikeMeasure_eq`, `tendsto_symG2M2Measure_lookalike_nhdsGT_zero` |
| Section 4.3 & Appendix B (`thm:lecam`) | Positivity, finiteness, and `(d, c)`-invariance of `n_hard`, and Le Cam / Pinsker testing lower bound | [`LeCamBounds.lean`](Papers/arxiv_2611_21863/LeCamBounds.lean) | `nHard`, `nHard_pos`, `nHard_scale`, `lecam_pinsker_lower_bound`, `lecam_pinsker_lower_bound_of_le_nHard` |
| Section 4.3 & Appendix B (`prop:tight`, `lem:continuity`, `cor:estimation`) | Product Hellinger affinity, Le Cam lower and LRT upper bounds, sample-size bracket, KL continuity at `c → 0⁺`, and minimax concentration estimation bound | [`TightnessContinuity.lean`](Papers/arxiv_2611_21863/TightnessContinuity.lean) | `symHellingerSq`, `lrtTest`, `tight_lower_bound`, `tight_lrt_upper_bound`, `tight_sample_size_lower_bound`, `tight_sample_size_upper_bound`, `tendsto_klDiv_symG2M2_lookalike_nhdsGT_zero`, `estimation_concentration_lower_bound` |
| Section 5 & Appendix B (`prop:gauss-end`, `prop:scaling`) | Symmetric Beta total-variation CLT, convergence `f_{θ_k} → N(0, v)` in TV, asymptotic testing lower bound, and kurtosis scalings | [`GaussianEnd.lean`](Papers/arxiv_2611_21863/GaussianEnd.lean) | `nGauss`, `nGauss_pos`, `tendsto_tvDist_centered_betaMeasure_gaussianReal_atTop`, `tendsto_tvDist_symG2M2Measure_gaussianReal_atTop`, `liminf_test_symG2M2Measure_gaussianEnd`, `excessKurtosis_fixedVar_sub_isBigO_atTop`, `excessKurtosis_fixedSep_sub_isBigO_atTop` |
| Appendix D & F.1 (`app:sweep`, `app:em-code`) | General two-type variance identity; marginal log-likelihood divergence for `c(1 - π) ≤ 1` and uniform boundedness for `c(1 - π) > 1` | [`Model.lean`](Papers/arxiv_2611_21863/Model.lean), [`Likelihood.lean`](Papers/arxiv_2611_21863/Likelihood.lean) | `variance_id_g2m2Measure`, `tendsto_g2m2LogLik_atTop_of_pure_end`, `not_bddAbove_g2m2LogLik_free_pi`, `g2m2Density_le_of_one_lt_right` |
| Appendix F.2 (`prop:mstep-mu`, `prop:mstep-sigma`, `prop:mstep-concave`, `prop:mstep-fisher`) | EM M-step mean concavity, forced `V⁻²` WLS weights, variance concavity region, Fisher scoring equivalence, ascent direction, and local linear convergence | [`MStep.lean`](Papers/arxiv_2611_21863/MStep.lean) | `mstepQ_eq_nodeSums`, `mstepA_posDef`, `existsUnique_globalMax_mstepQ_mu`, `gradQSigma_eq_zero_iff_wls`, `wls_weights_forced`, `strictConcaveOn_mstepQ_sigma`, `fisherUpdate_eq_add_inv_mulVec_grad`, `dotProduct_gradQSigma_fisherStep_pos`, `hasFDerivAt_fisherUpdate_at_fixed`, `fisherUpdate_local_linear_convergence` |

## Verification

Built and checked under Lean `v4.36.0` (`Papers.arxiv_2611_21863`):

- Scoped build: `lake build`
- Linter: `lake exe --no-build runLinter --no-build Papers.arxiv_2611_21863`
- Axioms: `lake exe axioms --module Papers.arxiv_2611_21863` (`propext`, `Classical.choice`, `Quot.sound` only)
