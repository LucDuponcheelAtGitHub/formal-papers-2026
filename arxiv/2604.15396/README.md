# Formalization of *A new equivalence to the Riemann Hypothesis by means of the Salem integral equation* (`arXiv:2604.15396v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical statement discrepancies or formalization notes were encountered in `arXiv:2604.15396v1` (`arXiv-5.tex`, lines 1–159). All definitions, preliminary identities, the main equivalence theorem, and the concluding equivalence formalize verbatim on canonical Mathlib and PaperLib carriers.

### Notation Alignment Notes

- **Riemann zeta symbol**: In `arXiv:2604.15396v1`, the authors denote the Riemann zeta function by $\xi(s)$ rather than $\zeta(s)$ (reserving $\eta(s)$ for the Dirichlet eta function). The Lean formalization uses Mathlib's canonical `riemannZeta` for $\zeta(s)$ and `Papers.arxiv_2604_15396.dirichletEta` for $\eta(s)$.
- **Measurability and boundedness on $(0, \infty)$**: In Lean 4 / Mathlib on `ℂ`, Lebesgue measurability on $(0, \infty)$ is represented canonically by `AEStronglyMeasurable f (volume.restrict (Ioi 0))` (equivalent to `AEMeasurable` on second-countable `ℂ`), and boundedness on $(0, \infty)$ is represented by `∃ M : ℝ, ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M`.

## Source & Attribution

- **Title**: *A new equivalence to the Riemann Hypothesis by means of the Salem integral equation*
- **Author(s)**: Benito J. González, Emilio R. Negrín
- **Copyright**: Copyright © 2026 Benito J. González, Emilio R. Negrín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15396 (`arXiv:2604.15396v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, preliminary identities, the main equivalence theorem, and the concluding equivalence ("A consequence") of `arXiv:2604.15396v1` (`arXiv-5.tex`, lines 1–159). Every theorem—including Salem's 1953 bounded-measurable equivalence (*C. R. Acad. Sci. Paris* **236** (1953), 1127–1128) and the Mellin transform evaluation for $(e^{xt} + 1)^{-1}$—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.

## Module Structure

- [`Papers/arxiv_2604_15396/DirichletEta.lean`](Papers/arxiv_2604_15396/DirichletEta.lean):
  - `dirichletEta`, `dirichletEta_of_ne_one`, `differentiable_dirichletEta`, & `dirichletEta_eq_zero_iff_riemannZeta_eq_zero`: entire analytic continuation of the Dirichlet eta function $\eta(s) = (1 - 2^{1 - s})\,\zeta(s)$ and zero equivalence on $\mathrm{Re} s < 1$.
  - `tendsto_dirichletEta_sum_range_of_re_pos` & `integral_Ioi_cpow_sub_one_div_exp_add_one`: partial-sum convergence on $\mathrm{Re} s > 0$ and Mellin transform evaluation $\int_0^\infty \frac{t^{s - 1}}{e^{xt} + 1}\,\mathrm{d}t = x^{-s}\,\Gamma(s)\,\eta(s)$.
  - `fermiMellinKernel`, `integrable_fermiMellinKernel`, `fourier_fermiMellinKernel`, & `contDiff_fourier_fermiMellinKernel`: $L^1$ integrability, explicit Fourier transform, and $C^\infty$ smoothness of the Fourier transform of the logarithmic pullback kernel $K_\delta(u) = e^{\delta u} / (e^{e^u} + 1)$.
- [`Papers/arxiv_2604_15396/Defs.lean`](Papers/arxiv_2604_15396/Defs.lean):
  - `CriticalStripRiemannHypothesis` & `riemannHypothesis_iff_criticalStripRiemannHypothesis`: equivalence between Mathlib's `RiemannHypothesis` and the critical-strip formulation on $0 < \mathrm{Re} s < 1$.
  - `salemIntegral`, `SalemBoundedCondition`, `salemPureMode`, & `SalemModeCondition`: the Salem integral operator $\int_{(0, \infty)} \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t$, Salem's bounded-measurable uniqueness condition, and the pure-imaginary power family $f_\gamma(t) = t^{i\gamma}$.
  - `salemPureMode_eq_exp`, `norm_salemPureMode`, `aestronglyMeasurable_salemPureMode`, & `salemBoundedCondition_imp_salemModeCondition`: measurability and unit modulus of $t^{i\gamma} = e^{i\gamma \ln t}$ on $(0, \infty)$.
  - `riemannZeta_eq_tsum_of_one_lt_re`, `tendsto_dirichletEta_partialSum`, `dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta`, & `salemIntegral_salemPureMode_eq`: Dirichlet series and continuation identities for $\zeta(s)$ and $\eta(s)$ together with Eq. (1) evaluated on $f(t) = t^{i\gamma}$.
- [`Papers/arxiv_2604_15396/Equivalence.lean`](Papers/arxiv_2604_15396/Equivalence.lean):
  - `riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero`: zero characterization $\zeta(\delta + i\gamma) = 0 \iff \forall x > 0,\; \int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} t^{i\gamma}\,\mathrm{d}t = 0$ on $0 < \delta < 1$.
  - `riemannHypothesis_iff_forall_ne_half_salemModeCondition`: equivalence of the Riemann Hypothesis with non-existence of pure-imaginary power solutions for all $\delta \in (0, 1) \setminus \{1/2\}$.
  - `riemannZeta_one_sub_eq_zero_iff`: functional-equation symmetry $\zeta(1 - s) = 0 \iff \zeta(s) = 0$ on $0 < \mathrm{Re} s < 1$.
  - `riemannHypothesis_iff_forall_gt_half_salemModeCondition`: **Main Theorem** — equivalence of the Riemann Hypothesis with non-existence of pure-imaginary power solutions for all $\delta \in (1/2, 1)$.
- [`Papers/arxiv_2604_15396/Consequence.lean`](Papers/arxiv_2604_15396/Consequence.lean):
  - `salemBoundedCondition_of_riemannHypothesis` & `salem_1953_equivalence`: proof of Salem's 1953 theorem via the logarithmic pullback $t = e^u$ and Wiener's $L^1(\mathbb{R})$ Tauberian uniqueness theorem (`MeasureTheory.Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero`).
  - `riemannHypothesis_iff_forall_ne_half_salemBoundedCondition` & `forall_ne_half_salemBoundedCondition_iff_salemModeCondition`: **Concluding Equivalence** ("A consequence") showing that bounded-measurable uniqueness for all $\delta \in (0, 1) \setminus \{1/2\}$ holds if and only if no pure-imaginary power solutions exist for all $\delta \in (0, 1) \setminus \{1/2\}$.

## Reusable PaperLib Modules

- `PaperLib.Analysis.Fourier.WienerTauberian`: Wiener's $L^1(\mathbb{R})$ Tauberian uniqueness theorem for kernels with smooth, everywhere nonvanishing Fourier transform (`MeasureTheory.Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero`).
