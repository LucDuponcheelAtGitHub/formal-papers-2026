# Can Deleterious Mutations Surf Deterministic Population Waves?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Can deleterious mutations surf deterministic population waves?* (`arXiv:2607.12864`).

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2607.12864`, *Can deleterious mutations surf deterministic population waves?* by Joao Luiz de Oliveira Madeira, Marcel Ortgiese, Sarah Penington).

### 1. Boundary Discrepancy at $T = 0$ in Lemma 7.14

* **Source location**: Section 7.4, Lemma 7.14 (equation `(7.80)`, `main.tex:1665-1686`).
* **Note**: Under Assumption 4(iii) (`main.tex:309-312`), the initial ratio control
  $$0 \le f_k(x) \le \hat{\pi}_k f_0(x)$$
  is imposed only for Lebesgue-almost every $x \in \mathbb{R}$. Lemma 7.14 nevertheless states that if $f^*_0 \equiv 0$, then for every $k \in \mathbb{N}$, **any $T \ge 0$**, and **any $x \in \mathbb{R}$**,
  $$u^*_k(T, x) \le \Bigl(\hat{\pi}_k \exp\bigl(-T \mathfrak{Q}_{\min}(1 - s_k)(1 - \mu)\bigr) + \phi_k(T)\Bigr) u_0(T, x).$$
  At $T = 0$, the mild and tracer solutions satisfy $u(0, x) = f(x)$ and $u^*(0, x) = f^*(x)$ pointwise for all $x \in \mathbb{R}$, so the bound reduces to $f^*_k(x) \le \hat{\pi}_k f_0(x)$. Because Assumption 4(iii) allows $f_k(x) > \hat{\pi}_k f_0(x)$ on a Lebesgue-null set (while Assumption 5(iii) only requires $f^*_k(x) \le f_k(x)$), `(7.80)` can fail at $T = 0$ on that null set.
* **Compiling counterexample**: [`lemma_7_14_zero_time_counterexample`](Papers/arxiv_2607_12864/TracerAsymptotics.lean) sets $m = 1$, $s_k = (1/2)^k$, $q_+(U) = 1$, $q_-(U) = U$, $\mu = 1/2$, $\hat{\pi} = \frac{1}{2} e_1$,
  $$f^*(x) = \mathbf{1}_{\{5\}}(x) e_1, \qquad f(x) = \mathrm{exampleInitialProfile}(x) + f^*(x),$$
  proves all standing hypotheses of Lemma 7.14 (`IsMonostableReaction`, `IsTracerInitialPair`, $f^*_0 \equiv 0$, `IsNonnegSeq piHat`, and $0 \le f_k(y) \le \hat{\pi}_k f_0(y)$ for $\lambda$-a.e. $y \in \mathbb{R}$), and proves that at $(T = 0, x = 5, k = 1)$ the right-hand side equals $0$ while $u^*_1(0, 5) = 1$.
* **Repairs in Lean**:
  * [`tracer_mutant_le_of_pos`](Papers/arxiv_2607_12864/TracerAsymptotics.lean): holds unconditionally for **all $T > 0$** and **all $x \in \mathbb{R}$** (by quasi-measure preservation of `brownianCoord T` when $T > 0$, which suffices for Theorem 2.7 as $T \to \infty$).
  * [`tracer_mutant_le_init_ae`](Papers/arxiv_2607_12864/TracerAsymptotics.lean): holds at **$T = 0$** for **$\lambda$-almost every $x \in \mathbb{R}$**.
  * [`tracer_mutant_le_of_pointwise`](Papers/arxiv_2607_12864/TracerAsymptotics.lean): holds for **all $T \ge 0$** and **all $x \in \mathbb{R}$** if Assumption 4(iii) is strengthened to hold pointwise everywhere on $\mathbb{R}$.

## Source & Attribution

- **Title**: *Can deleterious mutations surf deterministic population waves?*
- **Author(s)**: Joao Luiz de Oliveira Madeira, Marcel Ortgiese, Sarah Penington
- **Copyright**: Copyright © 2026 Joao Luiz de Oliveira Madeira, Marcel Ortgiese, Sarah Penington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12864 (`arXiv:2607.12864v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Mathematical Coverage**: Formalizes all compiled mathematical definitions, assumptions, lemmas, propositions, theorems, and remarks in `main.tex` (`arXiv:2607.12864`), including:
  - Global well-posedness and $\mathscr{C}^{1,2}$ regularity of the deterministic Muller's ratchet PDE system (**Theorem 2.1**, proved directly via Picard iteration and barrier estimates rather than quoting external particle-system convergence),
  - Uniform mutation-proportion sandwiches and $\ell_1$ convergence to equilibria in the monostable regime (**Theorem 2.4**),
  - Exact Fisher–KPP spreading speed $c^* = \sqrt{2 m ((1 - \mu) q_+(0) - q_-(0))}$ across all mutation classes (**Theorem 2.6**, proving the lower-speed bound directly in Lean rather than omitting by citation),
  - Tracer-dynamics well-posedness and uniform extinction of mutant-only labelled waves (**Theorem 2.7**),
  - Foutel-Rodier–Etheridge Fisher–KPP threshold $B \le 1 / (1 - \mu)$, strong Allee non-monostability, weak selection–low mutation Poisson limit (Section 3 and Appendix A.4), and all Appendix A.1–A.3 estimates.
- **Out of Scope**: Numerical PDE simulation plots (`Figure 1`, `PDE_sim.png` in the source bundle) are purely illustrative and not part of the mathematical claims.
- **Formalization notes**: One statement discrepancy at $T = 0$ in Lemma 7.14 is documented with a compiling counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map (`namespace Papers.arxiv_2607_12864`)

Root entry point: [Papers/arxiv-2607.12864.lean](Papers/arxiv_2607_12864/).

| Module | Contents & Corresponding Paper Sections |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2607_12864/Defs.lean) | Assumptions 1–5 (`IsFitnessSeq`, `IsBirthDeathPolyPair`, `IsInitialProfile`, `IsControlledInitialProfile`, `IsTracerInitialPair`), Definition 2.2 (`IsMonostableReaction`, `IsFisherKPPReaction`), $\ell_1(\mathbb{N}, \mathbb{R})$ reaction terms $F, F^*$ (`reactionTerm`, `tracerReactionTerm`) and $\ell_1$ bounds. |
| [SolutionDefs.lean](Papers/arxiv_2607_12864/SolutionDefs.lean) | Gaussian heat kernel and `heatSemigroup`, speed-$m$ `brownianMeasure`, weak/mild PDE solution predicates, equilibrium profile $\alpha_k$ (`alphaSeq`, Remark 2.3), $\mathfrak{Q}_{\min}, \mathfrak{Q}_{\max}$, $c^*$, $H_{\min}, H_{\max}, U_{\mathrm{eq}}, H_{\min,\delta}$. |
| [BrownianEstimates.lean](Papers/arxiv_2607_12864/BrownianEstimates.lean) | Translation/reflection symmetries, marginal Gaussian law (`hasLaw_brownianCoord`), semigroup identity, Appendix A.1 tail, interval, Roberts unit-tube, and Girsanov tilted-tube lower bounds (`Lemma A.2`). |
| [WeakSelection.lean](Papers/arxiv_2607_12864/WeakSelection.lean) | Foutel-Rodier–Etheridge (`foutelEtheridgeBirthPoly`, sharp threshold `B ≤ 1/(1-μ)`), strong Allee regime, multiplicative and epistatic fitness, Poisson limit (`Lemma A.5`), and concrete non-vacuity initial profiles (`exampleInitialProfile`, `exampleTracerProfile`). |
| [HeatEstimates.lean](Papers/arxiv_2607_12864/HeatEstimates.lean) | Speed-$m$ heat semigroup/convolution/approximate-identity estimates, Appendix A.1 Gaussian increment estimates (`Lemma A.1`), Duhamel Hölder/continuity estimates (`Lemma A.3`), and local Lipschitz continuity / $L_\infty$ measurability of $F$ (`Lemma 6.4`, `reactionTerm_lipschitz_on_bounded`). |
| [MildToWeak.lean](Papers/arxiv_2607_12864/MildToWeak.lean) | Mild-to-weak distributional solution bridge (`isWeakSolution_of_isMildSolution`, `Lemma 5.4`, Appendix A.3). |
| [ClassicalToDuhamel.lean](Papers/arxiv_2607_12864/ClassicalToDuhamel.lean) | Reconstruction of coordinatewise Duhamel representations from $\mathscr{C}^{1,2}$ PDEs and initial-time convergence. |
| [ParabolicRegularity.lean](Papers/arxiv_2607_12864/ParabolicRegularity.lean) | Parabolic Schauder $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R})$ regularity and classical PDE bridge for Duhamel representations with locally parabolic Hölder forcing. |
| [Uniqueness.lean](Papers/arxiv_2607_12864/Uniqueness.lean) | Uniform $L_\infty$ growth bounds and continuous Duhamel version (`Lemma 6.3`, `localMildSolution_memLp_top_and_continuous_version`), and Grönwall uniqueness (`Proposition 6.1`, `localMildSolution_ae_eq`, `continuousMildSolution_eq_on_slab`). |
| [Existence.lean](Papers/arxiv_2607_12864/Existence.lean) | Global Picard construction of the non-negative bounded mild solution (`exists_global_nonneg_mildSolution`) and weighted-slab existence (`Proposition 5.6`). |
| [FeynmanKac.lean](Papers/arxiv_2607_12864/FeynmanKac.lean) | General parabolic Feynman–Kac representation (`Proposition 7.1`). |
| [WellPosedness.lean](Papers/arxiv_2607_12864/WellPosedness.lean) | Uniform parabolic Hölder continuity (`Lemma 6.5`), **Proposition 6.2** (`existsUnique_continuousMildSolution`), **Theorem 2.1** (`exists_globalMildSolution_and_unique_on_pos`, `continuousMildSolution`), and **Lemma 6.6** (`continuousMildSolution_norm_le_one`, `uniform_bound_total_mass`). |
| [FeynmanKacCoords.lean](Papers/arxiv_2607_12864/FeynmanKacCoords.lean) | Coordinatewise Feynman–Kac formulas (`Lemma 7.2`), strict positivity $u_0(T, x) > 0$, initial bounds, and source-influx comparison inequalities. |
| [LowerPropSeq.lean](Papers/arxiv_2607_12864/LowerPropSeq.lean) | Inductive lower proportion sequence $\underline{\pi}_k(T)$ (`Lemma 7.4`) and convergence $\underline{\pi}(T) \to (\alpha_k (\mathfrak{Q}_{\min}/\mathfrak{Q}_{\max})^k)$. |
| [UpperErrorSeq.lean](Papers/arxiv_2607_12864/UpperErrorSeq.lean) | Inductive upper error sequence $\phi_k(T)$ (`Lemma 7.5`), vanishing $\ell_1$ norm limit, and inductive convolution inequality. |
| [MutationProportions.lean](Papers/arxiv_2607_12864/MutationProportions.lean) | Uniform ratio sandwich (`Lemma 7.6`), total-mass equivalence (`Corollary 7.7`), **Theorem 2.4** (`exists_mutation_proportion_bounds`), and constant-$q_+$ limit (`Remark 2.5(ii)`). |
| [TracerContraction.lean](Papers/arxiv_2607_12864/TracerContraction.lean) | Linear pre-Picard Duhamel operator and slab contraction estimates (`Lemma A.4`). |
| [TracerPicard.lean](Papers/arxiv_2607_12864/TracerPicard.lean) | Local-to-global Picard existence, uniqueness, and Duhamel shift for the linear tracer PDE (Section 7.4 and Appendix A.2). |
| [TracerWellPosedness.lean](Papers/arxiv_2607_12864/TracerWellPosedness.lean) | Global existence, uniqueness, comparison $0 \le u^*_k \le u_k$ (`Proposition 7.12`), and tracer Feynman–Kac formula (`Lemma 7.13`). |
| [FisherKPPGrowth.lean](Papers/arxiv_2607_12864/FisherKPPGrowth.lean) | Fisher–KPP net-growth bounds, uniform spatial Hölder estimate for $u_0$ (`Lemma 7.8`), and logarithmic-horizon exponential growth (`Lemma 7.9`). |
| [SpreadingSpeed.lean](Papers/arxiv_2607_12864/SpreadingSpeed.lean) | Gaussian ball unimodality, subcritical mass propagation (`Lemma 7.10`), **Theorem 2.6** (`spreading_speed_Fisher_KPP`), and Foutel-Rodier–Etheridge non-vacuity witnesses. |
| [TracerAsymptotics.lean](Papers/arxiv_2607_12864/TracerAsymptotics.lean) | Wild-type tracer vanishing, **Lemma 7.14** (`tracer_mutant_le_of_pos`, `tracer_mutant_le_of_pointwise`, `tracer_mutant_le_init_ae`) plus $T = 0$ counterexample (`lemma_7_14_zero_time_counterexample`), **Theorem 2.7** (`tracer_dynamics_no_gene_surfing`), and joint non-vacuity witnesses. |

## Upstream Carriers & Dependencies

Built on Mathlib (`lp`, `Polynomial`, `MeasureTheory`, `ProbabilityTheory`), TauCeti (`TauCeti.Analysis.PDE.HeatKernel.Basic`, `TauCeti.Probability.BrownianMotion.Girsanov`), and PaperLib (`PaperLib.Probability.MarkovProcess.PathLawFamily`, `PaperLib.Probability.BrownianMotion.TwoBarrierReflection`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_12864'
lake exe axioms --module 'Papers.arxiv_2607_12864'
```
