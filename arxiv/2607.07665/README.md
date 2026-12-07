# Guidance Breaks the Fitted Operator: A Terminal-Fitted Repair for Classifier-Free Guidance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Shiheng Zhang, *Guidance Breaks the Fitted
Operator: A Terminal-Fitted Repair for Classifier-Free Guidance* (`arXiv:2607.07665v1`).

## Source & Attribution

- **Title**: *Guidance Breaks the Fitted Operator: A Terminal-Fitted Repair for Classifier-Free Guidance*
- **Author(s)**: Shiheng Zhang
- **Copyright**: Copyright © 2026 Shiheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07665 (`arXiv:2607.07665v1`); arXiv cs.LG / cs.NA / math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, hypotheses, lemmas, propositions, theorems, corollaries, and mathematical remarks
in Sections 1–3 and Appendices A–B of `arXiv:2607.07665v1` are formalized inside
`namespace Papers.arxiv_2607_07665` and verified solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture
hypotheses. Empirical neural-network checkpoint diagnostics and image-generation tables on
CIFAR-10 EDM and Stable Diffusion 1.5 in Section 4 and Appendices C–H are experimental benchmarks
outside the mathematical theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_07665/Defs.lean` | Model-free extrapolated denoiser `guidedDenoiser`, normalized residuals and guidance direction (`eq:guided-denoiser`, `eq:guided-flow`), frozen DDIM+CFG update `cfgFrozenStep` (`eq:cfg-step`), guided fitted step `guidedFittedStep` and `guidedFittedStepResidual` (`defn:gfitted`, `eq:g2-denoiser`, `eq:g2-residual`), trajectory `residualAmplification`, and scalar coordinate factors and step-size thresholds (`eq:AB`, `eq:mu`, `eq:exact-factor`, `eq:Gcfg`, `eq:Gw`, `eq:thresholds`, `eq:gfit-decomp`). |
| `Papers/arxiv_2607_07665/GaussianModel.lean` | Commuting class–marginal multivariate Gaussian model `IsCommutingClassMarginalPair` (`hyp:commuting`) on `EuclideanSpace ℝ ι`, simultaneous orthonormal diagonalization, linear posterior-mean denoiser `gaussianDenoiser`, Tweedie positive-semidefinite residual-exponent cap, and coordinate decoupling along any shared eigenbasis. |
| `Papers/arxiv_2607_07665/GuidedFlow.lean` | Layer classification under guidance (`prop:glayers`, `eq:crossover`), exact guided ODE propagator existence, uniqueness, and discriminative specialization (`lem:gfactor`, `eq:exact-factor`, `eq:exact-disc`), and reverse-ordering continuous-flow expansion (`rem:reverse`, `app:reverse`). |
| `Papers/arxiv_2607_07665/ClockBarrier.lean` | Guided clock barrier (`thm:gbarrier`, `eq:thresholds`, `eq:blowup`), large-weight $c/w$ threshold asymptotics, two-tier step-count guidance tax and working-scale bound (`cor:tax`, `eq:tax`), reflecting nonexpansive window (`rem:window`), model-free one-jump oversaturation limit (`rem:onejump`, `eq:onejump`), and limited-interval terminal cutoff (`rem:interval`). |
| `Papers/arxiv_2607_07665/FittedOperator.lean` | Gauge rectification ($\tilde{\xi} = \sigma^{-w}\xi$), third-order Taylor consistency and $w = 0$ DDIM collapse (`prop:gconsist`), positive 3-term contraction decomposition, universal coordinate sign preservation, terminal-regime exactness, and one-jump conditional projection (`prop:gfit-sign`, `eq:gfit-decomp`), uniqueness of the scalar terminal coefficient (`lem:g2-unique`), and finite $(1 + w)$ crossover residual-amplification tax (`prop:g2-crossover-tax`, `eq:g2-crossover-ratio`, `eq:g2-finite-tax`). |
| `Papers/arxiv_2607_07665/CrossoverAP.lean` | Uniform first-order log-defect bound $0 \le \log\Theta_K \le \frac{1+h}{4}w(w+2)h$ and 2-Wasserstein pushforward error bound via `TauCeti.wassersteinEDist` (`thm:cross-ap`), together with a concrete 3-layer commuting Gaussian and standard Gaussian $W_2$ witness. |
| `Papers/arxiv_2607_07665.lean` | Public umbrella module re-exporting all submodules. |
