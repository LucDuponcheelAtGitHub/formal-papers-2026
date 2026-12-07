# Characterisations of Kullback–Leibler Approximation by Finite Gaussian Mixtures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hien Duy Nguyen, *Characterisations of Kullback--Leibler approximation by finite Gaussian mixtures* (`arXiv:2604.10899v1`, 2026-04-13).

## Source & Attribution

- **Title**: *Characterisations of Kullback--Leibler approximation by finite Gaussian mixtures*
- **Author(s)**: Hien Duy Nguyen
- **Copyright**: Copyright © 2026 Hien Duy Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10899 (`arXiv:2604.10899`, `arXiv:2604.10899v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2604.10899v1` (Sections 2–5 and Appendix A, including the fixed-scale Gaussian-mixture approximation result of Norets and Pelenis (2012, Theorem 3) and the uniform compact-ball Gaussian-mixture approximation lemma) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproved conditional assumptions. All paper-specific declarations are placed in `namespace Papers.arxiv_2604_10899` on `EuclideanSpace ℝ (Fin d)`.

## Mathematical Summary

For Lebesgue probability densities $f$ on $\mathbb{R}^d$ and the class $\mathcal{M}$ (`gmmClass d`) of finite Gaussian mixture densities $g(x) = \sum_{j=1}^m \pi_j \varphi(x; \mu_j, \Sigma_j)$ with $\pi_j \ge 0$, $\sum_{j=1}^m \pi_j = 1$, and $\Sigma_j \succ 0$:

1. **Universal Necessity of Finite Second Moment**: Every $g \in \mathcal{M}$ admits $t_0 > 0$ with $\int_{\mathbb{R}^d} e^{t_0 \lVert x \rVert^2} g(x)\,\mathrm{d}x < \infty$ (`exists_integrable_exp_norm_sq_of_mem_gmmClass`). By the variational entropy inequality (`variational_entropy_inequality`), if $\mathrm{KL}(f \Vert g) < \infty$ for some $g \in \mathcal{M}$ — and in particular if $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ — then $\int_{\mathbb{R}^d} \lVert x \rVert^2 f(x)\,\mathrm{d}x < \infty$ (`hasFiniteSecondMoment_of_densityKL_lt_top`, `hasFiniteSecondMoment_of_iInf_densityKL_eq_zero`).
2. **Abstract Uniform-Integrability Sufficiency & Meta Theorem**: If densities $(g_m)$ satisfy $g_m > 0$ $F$-a.e., $f / g_m \to 1$ $F$-a.e., and uniform integrability of $(\log_+(f / g_m))$ under $F$, then $\mathrm{KL}(f \Vert g_m) \to 0$ (`tendsto_densityKL_zero_of_ui`), yielding the abstract equivalence $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0 \iff \int \lVert x \rVert^2 f(x)\,\mathrm{d}x < \infty$ (`iInf_densityKL_eq_zero_iff_of_class`).
3. **Finite Log-Moment and Orlicz/Bounded/$\mathcal{L}^p$ Classes**: On the class $\mathcal{F}_{\mathrm{Ent}}$ (`entClass d`) of continuous strictly positive densities with $\int f \log_+ f < \infty$, finite second moment is necessary and sufficient for vanishing Kullback–Leibler infimum over $\mathcal{M}$ (`iInf_densityKL_eq_zero_iff_of_mem_entClass`), immediately covering Orlicz-dominated (`orliczClass`), bounded (`boundedClass`), and $\mathcal{L}^p$ ($p > 1$, `lpClass`) subclasses.
4. **Fixed-Scale and Countable-Scale Support-Aware Classes**: On both the fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$ (`fssaClass d`) and its countable-scale extension $\mathcal{F}_{\mathrm{CSSA}}$ (`cssaClass d`), positive entropy $f \log_+ f$ is integrable (`integral_mul_posLog_le_of_isFssaWitness`, `integral_mul_posLog_le_of_isCssaWitness`) and $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0 \iff \int \lVert x \rVert^2 f(x)\,\mathrm{d}x < \infty$ (`iInf_densityKL_eq_zero_iff_of_mem_fssaClass`, `iInf_densityKL_eq_zero_iff_of_mem_cssaClass`).
5. **Sharpness and Counterexamples on $\mathbb{R}$**:
   - The gap-supported step density $f_\star$ (`gapDensity`) satisfies $f_\star \in \mathcal{F}_{\mathrm{CSSA}}$, $f_\star \notin \mathcal{F}_{\mathrm{FSSA}}$, and $f_\star \notin \mathcal{F}_{\mathrm{Ent}}$, proving $\mathcal{F}_{\mathrm{FSSA}} \subsetneq \mathcal{F}_{\mathrm{CSSA}}$ (`fssaClass_ssubset_cssaClass`, `gapDensity_counterexample`).
   - The tent-comb density $f_\natural$ (`tentCombDensity`) satisfies $f_\natural \in \mathcal{F}_{\mathrm{Ent}}$, has finite second moment, and satisfies $f_\natural \notin \mathcal{F}_{\mathrm{CSSA}}$ (`tentCombDensity_counterexample`, `exists_mem_entClass_notMem_cssaClass`), showing $\mathcal{F}_{\mathrm{Ent}}$ and $\mathcal{F}_{\mathrm{CSSA}}$ are incomparable.
   - For any fat Cantor set $A \subseteq [0, 1]$ (`IsFatCantorSet`, explicitly inhabited by `fatCantorExample`), the normalized indicator density $f^\dagger = \lambda(A)^{-1} \mathbf{1}_A$ (`fatCantorDensity`) has finite second moment and $\inf_{g \in \mathcal{M}} \mathrm{KL}(f^\dagger \Vert g) = 0$, yet $f^\dagger \notin \mathcal{F}_{\mathrm{Ent}} \cup \mathcal{F}_{\mathrm{CSSA}}$ (`fatCantorDensity_counterexample`, `exists_kl_approximable_notMem_entClass_union_cssaClass`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Appendix A (`sec:notation`, `thm:vitali`, `lem:logsum`, `lem:variational`) | `Papers/arxiv_2604_10899/Preliminaries.lean` | `IsProbDensity`, `densityMeasure`, `posSupport`, `HasFiniteSecondMoment`, `densityKL`, `gmmClass`, `closedCube`, `IsClosedCube`, `IsAnchoredCube`, `IsPartitionCube`, `IsAdjacentCubeFamily`, `IsUniformlyIntegrableNonneg`, `vitali_convergence_nonneg`, `log_sum_inequality`, `variational_entropy_inequality` |
| Section 3 & Appendix A (`sec:meta`, `prop:UIKL`, `lem:gauss-exp`, `thm:necessity`, `thm:metaiff`, `lem:compactapprox`) | `Papers/arxiv_2604_10899/CompactApprox.lean` | `tendsto_densityKL_zero_of_ui`, `exists_integrable_exp_norm_sq_of_mem_gmmClass`, `hasFiniteSecondMoment_of_densityKL_lt_top`, `hasFiniteSecondMoment_of_iInf_densityKL_eq_zero`, `iInf_densityKL_eq_zero_iff_of_class`, `gaussianMollify`, `exists_mem_gmmClass_sup_sub_lt` |
| Sections 4.1–4.2 (`def:Fent`, `thm:entclass-UI`, `cor:orlicz`, `cor:bounded`, `lem:plogp`, `cor:Lp`) | `Papers/arxiv_2604_10899/LogMomentClasses.lean` | `entClass`, `exists_ui_gmm_seq_of_mem_entClass`, `iInf_densityKL_eq_zero_iff_of_mem_entClass`, `DominatesPosEntropy`, `orliczClass`, `iInf_densityKL_eq_zero_iff_of_mem_orliczClass`, `boundedClass`, `iInf_densityKL_eq_zero_iff_of_mem_boundedClass`, `mul_posLog_le_rpow_div_sub_one`, `lpClass`, `iInf_densityKL_eq_zero_iff_of_mem_lpClass` |
| Section 4.3 & Lemma 4.11 (`def:Sfix`, `thm:Sfixiff`, `lem:Sfix-entropy`) | `Papers/arxiv_2604_10899/FixedScaleClass.lean` | `logOscillation`, `IsFssaWitness`, `fssaClass`, `unitIntervalIndicator_mem_fssaClass`, `integrable_mul_posLog_of_isFssaWitness`, `integral_mul_posLog_le_of_isFssaWitness`, `iInf_densityKL_eq_zero_iff_of_mem_fssaClass` |
| Section 4.4 (`def:Scnt`, `prop:Scnt-entropy`, `lem:KL-convex`, `thm:Scntiff`) | `Papers/arxiv_2604_10899/CountableScaleClass.lean` | `pieceMass`, `normalizedPieceDensity`, `IsCssaWitness`, `cssaClass`, `fssaClass_subset_cssaClass`, `integrable_mul_posLog_of_mem_cssaClass`, `integral_mul_posLog_le_of_isCssaWitness`, `densityKL_finset_sum_le`, `iInf_densityKL_eq_zero_iff_of_mem_cssaClass` |
| Section 5 (`prop:Scnt-strict`, `def:fatcantor`, `prop:routes-not-exhaustive`) | `Papers/arxiv_2604_10899/SupportCounterexamples.lean` | `gapNormConst`, `gapSupportInterval`, `gapDensity`, `fssaClass_ssubset_cssaClass`, `gapDensity_counterexample`, `IsFatCantorSet`, `fatCantorExample`, `isFatCantorSet_fatCantorExample`, `fatCantorDensity`, `fatCantorDensity_counterexample`, `exists_kl_approximable_notMem_entClass_union_cssaClass` |
| Section 5 (`prop:Ent-not-Scnt`) | `Papers/arxiv_2604_10899/TentCounterexample.lean` | `tentWidth`, `tentCount`, `tentCenter`, `tentPeak`, `tentBlock`, `tentUnnormDensity`, `tentNormConst`, `tentCombDensity`, `tentCombDensity_counterexample`, `exists_mem_entClass_notMem_cssaClass`, `not_entClass_subset_cssaClass` |
| Paper Umbrella | `Papers/arxiv_2604_10899.lean` | Re-exports all seven modules above |
