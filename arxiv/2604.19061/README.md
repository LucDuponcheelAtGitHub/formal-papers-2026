# Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels (`arXiv:2604.19061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tadashi Wadayama and Takumi Takahashi, *"Three-Module SC-VAMP for
LDPC-Coded Nonlinear Channels"* (`arXiv:2604.19061v1`), verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels*
- **Author(s)**: Tadashi Wadayama, Takumi Takahashi
- **Copyright**: Copyright © 2026 Tadashi Wadayama, Takumi Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19061 (`arXiv:2604.19061v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom footprint**: Every declaration in `Papers.arxiv_2604_19061` is proved **under standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered mathematics**: All mathematical models, definitions, identities, and analytical claims
  in Sections II, III, and IV of `arXiv:2604.19061v1`, including:
  1. BPSK modulation, hard decision, BER/MSE equivalence ($\mathrm{MSE} = 4 \cdot \mathrm{BER}$),
     binary parity-check codes, uniform codeword priors, the nonlinear AWGN channel
     $Y = f(\bm{H}X) + Z$, the Markov chain $X \to W \to Y$, and the i.i.d. $\mathcal{N}(0, 1/M)$
     mixing matrix ensemble;
  2. Multivariate score functions, scalar Fisher information, Tweedie's posterior mean formula,
     pointwise divergence-variance identity, Brown's Fisher-information identity
     $\mathbb{E}[v_{\mathrm{post}}]/v = 1 - (v/n)J_{U,v}$, universal extrinsic updates,
     expectation-propagation Gaussian product quadratic completion, Onsager clipping to
     $[\varepsilon, 1 - \varepsilon]$, and tilted distributions for Modules C and A;
  3. Generic $L$-step Markov chain factorization, stochastic-kernel Markov chain $X \to W \to Y$
     (Assumption 1), Gaussian pseudo-observation density equivalence (Assumption 2), and the
     score-based 3-module iteration schedule with parallel execution of Modules A and B;
  4. **Module C (SISO-LMMSE)**: posterior precision/covariance/means, strict LMMSE optimality,
     Tweedie derivative identities on the marginal quadratic exponent, dual Woodbury identity, trace
     conservation law $N\alpha_x^C + M\alpha_w^C = N$, spectral eigenvalue formulas, strict Onsager
     bounds $\alpha_x^C \in (0, 1]$ and $\alpha_w^C \in [0, 1)$, and block-diagonal reduction;
  5. **Module A (Nonlinear Likelihood)**: general and component-wise likelihood factorization,
     $Q$-point physicists' Gauss--Hermite quadrature rule (weight positivity, polynomial exactness
     up to degree $2Q - 1$, $Q \to \infty$ convergence), and exact linear specialization $f = \mathrm{id}$;
  6. **Module B (LDPC BP Denoiser)**: bipartite Tanner graph, BPSK input LLRs, log-domain
     sum-product BP, single-parity-check marginal exactness, uncoded ($H_p = 0$)
     divergence-variance identity, exact Bayes MMSE codeword denoiser, Onsager clipping, and LLR
     subtraction;
  7. **Three-Module SC-VAMP & Channel Specializations**: initialization
     $(\bm{r}_x, v_x) = (\bm{0}, 1)$, $(\bm{r}_w, v_w) = (\bm{y}, \sigma^2)$, outer iteration loop,
     hard decision, all-iteration variance positivity, $Q \to \infty$ Gauss--Hermite outer-step
     convergence, exact multi-iteration reduction to 2-module SC-VAMP for $f = \mathrm{id}$ via the
     Woodbury matrix inversion lemma, `No Onsager` precision double-counting and `LLR Turbo`
     baselines, $f = \tanh$ channel specialization, block-diagonal decoupling across blocks, and an
     end-to-end instantiation on a concrete rate-1/2 parity-check code.
- **Empirical experiments boundary**: The empirical Monte Carlo BER/MSE plots for $N = 128$ to
  $2304$ and SFB capacity curves in Section IV are numerical simulations in the source paper; their
  underlying analytical formulations (BER/MSE relation, precision double-counting under missing
  Onsager subtraction, LLR subtraction vs symbol-domain Onsager subtraction, $f = \tanh$
  Gauss--Hermite convergence, and block-diagonal decoupling) are formalized here.

## Section-to-Module Mapping

| Paper Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II-A, II-B, IV (Notation, Channel, Markov Chain, Metrics) | `Papers/arxiv_2604_19061/ChannelModel.lean` | `bpskBit`, `bpskHardDecision`, `meanSquaredError_eq_four_mul_bitErrorRate`, `ParityCheckCode`, `IsCodeword`, `uniformCodewordMeasure`, `NonlinearChannel`, `jointChannelMeasure`, `condIndepFun_jointChannelMeasure`, `iidGaussianMatrixMeasure`, `concreteRateHalfCode` |
| Sec. II-A, II-C, III-A2 (Score, Tweedie, Brown's Identity, EP Extrinsic, Tilted Modules) | `Papers/arxiv_2604_19061/ScoreTweedieOnsager.lean` | `smoothedDensity`, `scoreFun`, `scalarFisherInfo`, `tweediePostMean_eq_add_smul_score`, `avg_deriv_tweediePostMean_eq_div`, `brown_onsager_fisher_identity_1d`, `expected_tweediePostVar_div_eq_sub_fisher`, `extrinsicMean`, `extrinsicVar`, `clipOnsager`, `gaussian_product_exponent_identity`, `tiltedPostMeanCX_eq_tweedie`, `tiltedPostMeanCW_eq_tweedie`, `tiltedPostMeanAW_eq_tweedie` |
| Sec. III-A1, III-A2 (Multi-Module Markov Chain, Assumptions 1--2, Generic Schedule) | `Papers/arxiv_2604_19061/GenericFramework.lean` | `MarkovChainTuple`, `markovChainMeasure`, `integral_chainJointDensity_eq_one`, `threeStageMarkovMeasure`, `condIndepFun_threeStageMarkovMeasure`, `pseudoObsMeasure_eq_withDensity`, `tiltedPostVarCX`, `tiltedPostVarCW`, `tiltedPostVarAW`, `SCVAMPMessages`, `genericThreeModuleStep`, `genericThreeModuleRun`, `genericThreeModuleStep_parallel_comm` |
| Sec. III-B1, IV-B (Module C: SISO-LMMSE, Woodbury, Spectral, Block-Diagonal) | `Papers/arxiv_2604_19061/ModuleC.lean` | `moduleCPrecisionX`, `moduleCCovX`, `moduleCPostMeanX`, `moduleCPostMeanW`, `moduleC_lmmse_optimality`, `moduleC_tweedie_x`, `moduleC_tweedie_w`, `moduleCCovW_woodbury`, `moduleC_alpha_conservation`, `moduleCAlphaX_eq_sum_eigenvalues`, `moduleCAlphaW_eq_sum_eigenvalues_dual`, `blockDiagChannelFin`, `moduleCCovX_blockDiag`, `moduleCAlphaX_blockDiag` |
| Sec. III-B2, IV-B (Gauss--Hermite Quadrature Rule & $Q \to \infty$ Convergence) | `Papers/arxiv_2604_19061/GaussHermite.lean` | `ghNode`, `ghWeight`, `ghWeight_pos`, `ghQuadrature_exact`, `sum_ghWeight_eq_sqrt_pi`, `tendsto_ghQuadrature` |
| Sec. III-B2 (Module A: Nonlinear Likelihood, Componentwise Factorization, GH, $f = \mathrm{id}$) | `Papers/arxiv_2604_19061/ModuleA.lean` | `moduleAPartitionZ`, `moduleAPostMean_eq_tweedie`, `moduleAPostMean_componentwise`, `moduleAScore_componentwise`, `moduleAPostVar_componentwise`, `ghModuleAPostMean`, `ghModuleAPostVar`, `tendsto_ghModuleAExtrinsicClipped`, `moduleAAlpha_id`, `moduleAExtrinsic_id` |
| Sec. III-B3 (Module B: LDPC Tanner Graph, BP Denoiser, SPC Exactness, MMSE, Turbo) | `Papers/arxiv_2604_19061/ModuleB.lean` | `bpskInputLLR`, `tannerGraph`, `tannerGraph_isColorable`, `bpStep`, `bpRun`, `bpPosteriorLLR`, `singleParityCheck_bp_exact`, `avg_deriv_moduleBPostMean_zero_matrix`, `exactCodePostMean`, `avg_deriv_exactCodePostMean_eq_div`, `moduleBExtrinsicClipped`, `llrTurboExtrinsicLLR` |
| Sec. III-B, IV-A, IV-B (3-Module SC-VAMP Loop, 2-Module Equivalence, Baselines, $\tanh$) | `Papers/arxiv_2604_19061/ThreeModuleSCVAMP.lean` | `scvampInit`, `scvampStep`, `scvampRun`, `ghScvampRun`, `scvampHardDecision`, `scvampRun_var_pos`, `tendsto_ghScvampStep`, `moduleCCovX_id_eq_woodbury`, `moduleCPostMeanX_id_eq_woodbury`, `scvampRunUnclipped_id_eq_twoModule`, `scvampRun_id_eq_twoModule_of_alpha_mem`, `noOnsagerRun`, `noOnsager_moduleA_id_precision`, `llrTurboRun`, `tanhChannel`, `moduleCExtrinsicXClipped_blockDiag_blockSlice`, `concreteTanhBlockChannel_scvamp_valid` |
| Root Umbrella | `Papers/arxiv_2604_19061.lean` | Re-exports all eight modules above |
