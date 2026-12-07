# Formalization of arXiv:2607.15035v1 — *A Correlation-Gap Bound for Nonlinear Gaussian PCA*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *A Correlation-Gap Bound for Nonlinear Gaussian PCA*
- **Authors**: Minbo Gao, Zhengfeng Ji, Chenghua Liu
- **Copyright**: Copyright © 2026 Minbo Gao, Zhengfeng Ji, and Chenghua Liu (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` file)
- **Source**: [`https://arxiv.org/abs/2607.15035`](https://arxiv.org/abs/2607.15035) (`arXiv:2607.15035v1`, `cs.DS`, `cs.IT`, `math.IT`, submitted 2026-07-16, updated 2026-07-17; compiled source `main.tex`, `latest_version = v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_2607_15035/` and `Papers/arxiv_2607_15035.lean`), together with `README.md`, is an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external-pillar axioms.
- **Paper namespace**: Every paper-specific definition, lemma, and theorem lives strictly inside `namespace Papers.arxiv_2607_15035`.
- **Canonical library dependencies**:
  - `Mathlib`: `PosPart.posPart` (`x⁺`), `Matrix.orthogonalGroup`, `Matrix.PosSemidef`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, `Matroid.unif`, `ProbabilityTheory.iIndepFun`.
  - `TauCeti`: `TauCeti.decSort`, `TauCeti.MajorizedBy`, `TauCeti.robinHood`, `TauCeti.Analysis.Convex.PermutationOrbit`, `TauCeti.Analysis.InnerProductSpace.SchurHorn`, `TauCeti.Analysis.Matrix.{Eigenvalues.Basic,EuclideanLin}`, `TauCeti.Analysis.SpecialFunctions.Gamma.Stirling`, `TauCeti.Probability.Distributions.Gaussian.{Affine,Cdf,CovMatrix}`.
  - `PaperLib`:
    - `PaperLib.Analysis.Convex.Majorization` (`TauCeti.MajorizedBy.sum_comp_le_of_convexOn`)
    - `PaperLib.Analysis.InvertibleMap.NormalizingFlow` (`Analysis.stdGaussianPiMeasure`)
    - `PaperLib.Optimization.CorrelationGap.Basic` (`Optimization.multilinearExt`)
    - `PaperLib.Probability.Gaussian.MallatZeitouni` (`ProbabilityTheory.topEnergy`, `ProbabilityTheory.tailEnergy`, `ProbabilityTheory.topThresholdObj`, variational threshold duality, deterministic layer-cake identity, standard Gaussian square moments, `ProbabilityTheory.MallatZeitouniConjecture`, `ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture`, and `ProbabilityTheory.mallatZeitouniConjecture_iff_retainedEnergy`)
    - `PaperLib.Optimization.CorrelationGap.UniformMatroid` (`Matroid.finsetRk_unifOn`, `Matroid.finsetRk_unif`, `Optimization.binomialTruncExpectation`, Robin Hood transfer descent on `multilinearExt`, `Optimization.uniformMatroidCorrelationGap`, `Optimization.integral_min_sum_bernoulli_ge`, `Optimization.integral_min_card_gt_ge`)
    - `PaperLib.Optimization.CorrelationGap.UniformMatroidAsymptotics` (`Optimization.correlationGapConst`, `Optimization.limitingCorrelationGapConst`, rank monotonicity, Poisson limit convergence $c_{d, r} \downarrow \gamma_d$, and Stirling asymptotic expansions of $\gamma_d^{-1}$)
- **Umbrella module**: `Papers/arxiv_2607_15035.lean` (`Papers.arxiv_2607_15035`).
- **Scope notes**:
  - Covers every compiled definition, conjecture, lemma, and theorem in Sections 1–3 of `arXiv:2607.15035v1`.
  - Conjecture 1 (, the 2011 Mallat–Zeitouni conjecture) is an open mathematical problem stated in Section 1 as motivational background; both its reconstruction-error form (`ProbabilityTheory.MallatZeitouniConjecture`) and its retained-energy form (`ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture`) are formalized as `Prop` definitions, and their equivalence (`Papers.arxiv_2607_15035.mallat_zeitouni_conjecture_equiv`) is proved unconditionally.
  - Both the uniform-matroid Bernoulli bound of Kashaev and Santiago (2023) used in Lemma 5 and the monotone convergence $c_{d,r} \downarrow \gamma_d$ as $r \to \infty$ are proved directly under standard Lean axioms via multilinear Robin Hood transfer descent and elementary monotonicity.
  - The formalization generalizes Lemma 3 (`threshold_identity`, for all `d : ℕ`) and Theorem 2 (`main_theorem`, for all `1 ≤ d` without a redundant `d ≤ p` binder, since `S.rank ≤ p < d` places `d > p` automatically in the low-rank equality branch and `d < S.rank` entails `d < p`).

## Mathematical Overview

1. **Setup and Gaussian PCA functionals (`Defs.lean`)**:
   - Builds on `PosPart.posPart` ($x_+ = \max(x, 0)$), `TauCeti.decSort` ($a_{[1]} \ge \cdots \ge a_{[p]}$), `ProbabilityTheory.topEnergy` ($\mathrm{Top}_d(a)$), `ProbabilityTheory.tailEnergy`, `TauCeti.MajorizedBy` ($x \preceq y$), `Matroid.unif` ($\rho_d(S) = \min(d, |S|)$), and `Analysis.stdGaussianPiMeasure` ($N(0, I_p)$).
   - For a covariance matrix $\Sigma \in \mathbb{R}^{p \times p}$, defines `symmPart`, the sorted eigenvalues $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$ (`sortedEigenvalues`), proves $r = \mathrm{rank}(\Sigma) = |\{i : \lambda_i > 0\}|$ (`rank_eq_card_pos_sortedEigenvalues`), and defines the squared projection vector (`sqProjVec`), basis retained energy $\mathcal{R}_d(V; \Sigma)$ (`retainedEnergy`), optimal retained energy $\mathrm{OPT}_d(\Sigma) = \sup_{V \in O(p)} \mathcal{R}_d(V; \Sigma)$ (`optRetainedEnergy`), Karhunen–Loève retained energy $\mathrm{KL}_d(\Sigma)$ (`klRetainedEnergy`, `klRetainedEnergyVec`), the one-dimensional hinge expectation $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ (`hingeGaussianExpectation`), and the deterministic threshold relaxation $\mathsf{U}_d(\lambda)$ (`thresholdRelaxationObj`, `thresholdRelaxation`).
2. **Preliminaries, Karhunen–Loève feasibility, and low-rank equality (`LowRank.lean`)**:
   - Recalls the $d$-subset maximization identity (`topEnergy_eq_max_subset`), the prefix-sum and permutohedron characterizations of majorization (`majorizedBy_iff_prefixSum`, `majorizedBy_iff_mem_convexHull`), the uniform-matroid rank identity (`uniformMatroidRank_eq_min`), and the equivalence of the two Mallat–Zeitouni conjecture forms (`mallat_zeitouni_conjecture_equiv`).
   - Proves Parseval norm preservation (`sum_sqProjVec_eq_norm_sq`), $\mathbb{E}\|g\|_2^2 = \mathrm{Tr}(\Sigma)$ (`integral_norm_sq_multivariateGaussian_zero`), $\mathcal{R}_d(V; \Sigma) \le \mathrm{OPT}_d(\Sigma) \le \mathrm{Tr}(\Sigma)$, eigenbasis realization $\mathcal{R}_d(V_{\mathrm{KL}}; \Sigma) = \mathrm{KL}_d(\Sigma)$ (`exists_orthogonalGroup_retainedEnergy_eq_klRetainedEnergy`), Karhunen–Loève feasibility $\mathrm{KL}_d(\Sigma) \le \mathrm{OPT}_d(\Sigma)$ (`klRetainedEnergy_le_optRetainedEnergy`), and the low-rank branch $r \le d \implies \mathrm{OPT}_d(\Sigma) = \mathrm{KL}_d(\Sigma) = \mathrm{Tr}(\Sigma)$ (`optRetainedEnergy_eq_trace_of_rank_le`, `klRetainedEnergy_eq_trace_of_rank_le`, `optRetainedEnergy_eq_klRetainedEnergy_of_rank_le`).
3. **Deterministic threshold relaxation (`ThresholdRelaxation.lean`)**:
   - Recalls Lemma 3: `threshold_identity` and `threshold_identity_iInf`.
   - Proves integrability and convexity of $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ (`convexOn_hingeGaussianExpectation`), the marginal Gaussian projection identity $\mathbb{E}((v_i^\top g)^2 - \tau)_+ = h_\tau((V^\top \Sigma V)_{i,i})$ (`integral_posPart_sqProjVec_sub_eq_hingeGaussianExpectation`), Schur–Horn majorization $\mu \preceq \lambda$ (`isMajorizedBy_diag_conj_sortedEigenvalues`), and Karamata's inequality (`sum_hingeGaussianExpectation_diag_le_sortedEigenvalues`).
   - Establishes Lemma 4: $\mathcal{R}_d(V; \Sigma) \le \mathsf{U}_d(\lambda)$ (`retainedEnergy_le_thresholdRelaxation`) and $\mathrm{OPT}_d(\Sigma) \le \mathsf{U}_d(\lambda)$ (`optRetainedEnergy_le_thresholdRelaxation`).
4. **Bernoulli correlation gap and layer-cake comparison (`LayerCake.lean`)**:
   - Recalls Lemma 5: `uniform_matroid_bernoulli` and `uniform_matroid_bernoulli_card_gt` from `PaperLib.Optimization.CorrelationGap.UniformMatroid`.
   - Defines Gaussian squared-coordinate exceedance probabilities $q_i(t) = \mathbb{P}(\lambda_i Z_i^2 > t)$ (`sqGaussianTailProb`) and their sum $m(t)$ (`sqGaussianLevelSum`), proves the Tonelli representation $\mathrm{KL}_d(\lambda) = \int_0^\infty \mathbb{E}\min(d, N_t)\,\mathrm{d}t$ (`klRetainedEnergyVec_eq_setIntegral_Ioi`), the hinge layer-cake identity (`hingeGaussianExpectation_eq_setIntegral_Ioi`), and the level-set integral formula $\mathsf{U}_d(\lambda) = \int_0^\infty \min(d, m(t))\,\mathrm{d}t$ (`thresholdRelaxation_eq_setIntegral_Ioi_min`).
   - Restricts to the $r = \mathrm{rank}(\Sigma)$ nonzero eigenvalues and concludes Lemma 6: $c_{d,r}\mathsf{U}_d(\lambda) \le \mathrm{KL}_d(\Sigma)$ (`correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergy`, `thresholdRelaxation_le_inv_correlationGapConst_mul_klRetainedEnergy`).
5. **Main correlation-gap bound, asymptotics, and witnesses (`MainTheorem.lean`)**:
   - Establishes monotonicity of $c_{d,r}$ and $c_{d,r}^{-1}$ in $r > d$, convergence $c_{d,r} \to \gamma_d$ (`correlationGapConst_antitone_right`, `inv_correlationGapConst_mono_right`, `tendsto_correlationGapConst_atTop`), and the Stirling asymptotic expansions $\gamma_d^{-1} = 1 + (2\pi d)^{-1/2} + O(d^{-1}) = 1 + O(d^{-1/2})$ (`inv_limitingCorrelationGapConst_asymptotics_second_order`, `inv_limitingCorrelationGapConst_asymptotics_first_order`).
   - Proves Theorem 2: `main_theorem`, `correlation_gap_bound_of_lt_rank`, basis-level forms (`retainedEnergy_le_inv_correlationGapConst_mul_klRetainedEnergy`, `retainedEnergy_le_inv_limitingCorrelationGapConst_mul_klRetainedEnergy`), and the arbitrary-probability-space `HasLaw` random-vector form (`integral_topEnergy_sqProjVec_le_of_hasLaw`).
   - Provides concrete non-degenerate intended-domain witnesses in $\mathbb{R}^3$ for both branches (`exampleCovMatrix_witness` on $\Sigma = \mathrm{diag}(3, 2, 1)$, $d = 1 < r = 3$, and `exampleLowRankCovMatrix_witness` on $\Sigma = \mathrm{diag}(2, 0, 0)$, $r = 1 \le d = 2$).

## Source-to-Module Mapping

All paper-specific declarations below live in `namespace Papers.arxiv_2607_15035` unless a shared `PaperLib` namespace is shown explicitly.

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Conjecture 1 (, , lines 187–200, 214–221) | `PaperLib/.../MallatZeitouni.lean`, `LowRank.lean` | `ProbabilityTheory.MallatZeitouniConjecture`, `ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture`, `mallat_zeitouni_conjecture_equiv` |
| Sec. 2, $x_+$, $a_{[j]}$, $\mathrm{Top}_d(a)$ (lines 261–275) | `Mathlib`, `TauCeti`, `PaperLib/.../MallatZeitouni.lean`, `LowRank.lean` | `PosPart.posPart`, `TauCeti.decSort`, `ProbabilityTheory.topEnergy`, `ProbabilityTheory.tailEnergy`, `topEnergy_eq_max_subset` |
| Sec. 2, $\mathcal{R}_d(V; \Sigma)$, $\mathrm{OPT}_d(\Sigma)$, $\lambda_i$, $r = \mathrm{rank}(\Sigma)$, $\mathrm{KL}_d(\Sigma)$ (lines 277–310) | `Defs.lean`, `LowRank.lean` | `sortedEigenvalues`, `rank_eq_card_pos_sortedEigenvalues`, `sqProjVec`, `retainedEnergy`, `optRetainedEnergy`, `klRetainedEnergyVec`, `klRetainedEnergy`, `klRetainedEnergy_le_optRetainedEnergy` |
| Sec. 2, Majorization $x \preceq y$ and uniform-matroid rank $\rho_d$ (lines 312–327) | `TauCeti`, `PaperLib/.../UniformMatroid.lean`, `LowRank.lean` | `TauCeti.MajorizedBy`, `majorizedBy_iff_prefixSum`, `majorizedBy_iff_mem_convexHull`, `Matroid.finsetRk_unif`, `uniformMatroidRank_eq_min` |
| Sec. 3, Threshold relaxation $\mathsf{U}_d(\lambda)$ (lines 399–409) | `Defs.lean` | `hingeGaussianExpectation`, `thresholdRelaxationObj`, `thresholdRelaxation` |
| Sec. 3.1, Lemma 3 (, lines 417–457) | `PaperLib/.../MallatZeitouni.lean`, `ThresholdRelaxation.lean` | `ProbabilityTheory.topThresholdObj`, `threshold_identity`, `threshold_identity_iInf` |
| Sec. 3.1, Lemma 4 (, lines 459–534) | `ThresholdRelaxation.lean` | `convexOn_hingeGaussianExpectation`, `integral_posPart_sqProjVec_sub_eq_hingeGaussianExpectation`, `isMajorizedBy_diag_conj_sortedEigenvalues`, `sum_hingeGaussianExpectation_diag_le_sortedEigenvalues`, `retainedEnergy_le_thresholdRelaxation`, `optRetainedEnergy_le_thresholdRelaxation` |
| Sec. 3.2, Lemma 5 (, lines 549–612) | `PaperLib/.../UniformMatroid.lean`, `LayerCake.lean` | `Optimization.correlationGapConst`, `Optimization.binomialTruncExpectation`, `Optimization.uniformMatroidCorrelationGap`, `uniform_matroid_bernoulli`, `uniform_matroid_bernoulli_card_gt` |
| Sec. 3.2, Lemma 6 (, lines 614–723) | `PaperLib/.../MallatZeitouni.lean`, `LayerCake.lean` | `sqGaussianTailProb`, `sqGaussianLevelSum`, `klRetainedEnergyVec_eq_setIntegral_Ioi`, `hingeGaussianExpectation_eq_setIntegral_Ioi`, `thresholdRelaxation_eq_setIntegral_Ioi_min`, `correlationGapConst_mul_thresholdRelaxation_le_klRetainedEnergy` |
| Sec. 3, 3.3 & Fig. 1, Theorem 2 (, , lines 349–387, 724–785) | `PaperLib/.../UniformMatroidAsymptotics.lean`, `LowRank.lean`, `MainTheorem.lean` | `Optimization.limitingCorrelationGapConst`, `correlationGapConst_antitone_right`, `tendsto_correlationGapConst_atTop`, `inv_limitingCorrelationGapConst_asymptotics_second_order`, `inv_limitingCorrelationGapConst_asymptotics_first_order`, `optRetainedEnergy_eq_trace_of_rank_le`, `klRetainedEnergy_eq_trace_of_rank_le`, `correlation_gap_bound_of_lt_rank`, `integral_topEnergy_sqProjVec_le_of_hasLaw`, `main_theorem`, `exampleCovMatrix_witness`, `exampleLowRankCovMatrix_witness` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2607_15035/Defs.lean` | Symmetric part, sorted eigenvalues, matrix rank characterization, squared projections, Gaussian PCA retained energies $\mathcal{R}_d(V; \Sigma)$, $\mathrm{OPT}_d(\Sigma)$, $\mathrm{KL}_d(\Sigma)$, and threshold relaxation $\mathsf{U}_d(\lambda)$ |
| `Papers/arxiv_2607_15035/LowRank.lean` | Preliminary characterizations ($d$-subset maximization, majorization, uniform-matroid rank, Mallat–Zeitouni equivalence), Parseval trace bounds, KL eigenbasis realization and feasibility, and low-rank equality ($r \le d$) |
| `Papers/arxiv_2607_15035/ThresholdRelaxation.lean` | Pointwise top-$d$ threshold identity (Lemma 3), convexity of $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$, Schur–Horn majorization and Karamata inequality, and domination $\mathrm{OPT}_d(\Sigma) \le \mathsf{U}_d(\lambda)$ (Lemma 4) |
| `Papers/arxiv_2607_15035/LayerCake.lean` | Uniform-matroid Bernoulli bound (Lemma 5), Gaussian exceedance probabilities, Tonelli and hinge layer-cake identities, integral representation of $\mathsf{U}_d(\lambda)$, and layer-cake comparison $c_{d,r}\mathsf{U}_d(\lambda) \le \mathrm{KL}_d(\Sigma)$ (Lemma 6) |
| `Papers/arxiv_2607_15035/MainTheorem.lean` | Monotonicity and Poisson convergence of $c_{d,r}$ to $\gamma_d$, Stirling asymptotics of $\gamma_d^{-1}$, main correlation-gap bound (Theorem 2) with basis-level and `HasLaw` corollaries, and concrete $\mathbb{R}^3$ high-rank and low-rank witnesses |
| `Papers/arxiv_2607_15035.lean` | Umbrella module re-exporting all submodules under `Papers/arxiv_2607_15035/` |
