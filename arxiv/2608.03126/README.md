# A note on relativistic kinetic Schauder estimates (`arXiv:2608.03126`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Weinan Wang,
*A note on relativistic kinetic Schauder estimates* (`arXiv:2608.03126`, `2026-08-04`).

## Formalization Notes

None.

All formalizable definitions, lemmas, theorems, propositions, corollaries, and mathematical remarks in the compiled source `0803.tex` (`arXiv:2608.03126`, `2026-08-04`; no `arxiv_metadata.json` revision suffix recorded in the local source directory) are mathematically sound and are formalized verbatim under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Notes on routine formalization details:
- In Lemma 2.1 (`\label{lem:conjugation}`, `0803.tex:103-113`), classical differentiability in $(t, x)$ and $C^2$ regularity in $v = \Phi(p)$ (equivalently $p$) are recorded explicitly as pointwise hypotheses in `Papers.arxiv_2608_03126.relativistic_eq_iff_kolmogorov`.
- In Remark 3.3 (`\label{rem:lorentz}`, `0803.tex:318-324`), the Lorentzian kinetic distance $d_L$ from Henderson--Snelson--Tarfulea--Tasković (`arXiv:2505.12017`, `(5.6)`) is realized explicitly as `Papers.arxiv_2608_03126.lorentzKineticDist` using the Lorentz boost to the rest frame of the reference momentum and the kinetic norm $\max(|\tilde{t}|^{1/2}, |\tilde{x}|^{1/3}, \|\tilde{p}\|)$, giving `lorentzKineticDist (t, x, p) (t, x, 0) = ‖p‖` identically.

## Source & Attribution

- **Title**: A note on relativistic kinetic Schauder estimates
- **Author**: Weinan Wang (Department of Mathematics, University of Oklahoma)
- **Copyright**: Copyright © 2026 Weinan Wang (retained under CC BY 4.0; no explicit copyright
  line is printed in `0803.tex`)
- **Source**: <https://arxiv.org/abs/2608.03126> (`arXiv:2608.03126v1`, `2026-08-04`; staged at
  `0803.tex` and `SOURCE_LICENSE.txt`; no separate
  `arxiv_metadata.json` version suffix is present in the staged folder)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is, without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2608_03126/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2608_03126.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the relativistic-to-Kolmogorov conjugation, oscillatory
  Fourier–Airy counterexamples, directional and Lorentzian Hölder bounds, and zero-source variants
  into Lean 4. No endorsement by or affiliation with the original author or copyright holder is
  implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2608_03126.lean`](Papers/arxiv_2608_03126/)
  (`'Papers.arxiv_2608_03126'`, declarations in `namespace Papers.arxiv_2608_03126`).
- **Scope**: Formalizes all compiled mathematical definitions, lemmas, theorems, propositions,
  corollaries, and quantitative remarks in `0803.tex` (lines 1–485
  up to `\end{document}`), proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. For Remark 3.3
  (`rem:lorentz`), which cites equation `(5.6)` of Henderson–Snelson–Tarfulea–Tasković
  (`arXiv:2505.12017`), the formalization defines the concrete canonical Lorentz-boost kinetic
  quasi-distance `lorentzKineticDist` and verifies `d_L((t, x, p), (t, x, 0)) = ‖p‖` together
  with the `N ^ (α / 3)` Lorentzian Hessian lower bound.
- **Canonical carriers**: Built on `EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ` equipped
  with the Frobenius norm (`Matrix.Norms.Frobenius`) and Loewner partial order (`MatrixOrder`),
  `MeasureTheory.lorentzFactor` and `MeasureTheory.relativisticVelocity`, `fderiv`, `gradient`,
  Mathlib's `Laplacian.laplacian`, `ContDiff`/`ContDiffOn`, and Bochner integrals over `(0, ∞)`.

| Module | Source section (`0803.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`CylindersAndHolder.lean`](Papers/arxiv_2608_03126/CylindersAndHolder.lean) | Section 2 (lines 73–101) | `relMomentum`, `contDiff_relativisticVelocity`, `norm_relativisticVelocity_sub_le`, `kineticCylinder`, `cylinderLinfNorm`, `momentumHolderSeminorm`, `momentumHolderNorm`, `spatialHolderSeminorm`, `momentumBallHolderNorm`, `outerProd`, `coeffA`, `coeffB`, `coeffA_loewner_bounds_ball`, `coeffA_loewner_bounds_unit_ball` |
| [`Conjugation.lean`](Papers/arxiv_2608_03126/Conjugation.lean) | Section 2 (lines 103–182) | `timeDeriv`, `spaceGrad`, `momGrad`, `momHessian`, `IsRelativisticSolutionAt`, `IsRelativisticSolutionOn`, `IsKolmogorovSolutionAt`, `IsUniformlyEllipticCoeffs`, `isUniformlyEllipticCoeffs_coeffAB`, `hsttQ`, `hsttR`, `hsttTildeA_eq_one`, `hsttTildeB_eq_zero`, `relVelJacobian`, `jacobian_coeffA_mul_transpose`, `jacobian_coeffB_add_trace_coeffA_hessian`, `relativistic_eq_iff_kolmogorov`, `isRelativisticSolutionOn_of_kolmogorov` |
| [`KolmogorovMode.lean`](Papers/arxiv_2608_03126/KolmogorovMode.lean) | Section 3 (lines 184–290, 419–426) | `integrableOn_pow_mul_exp_cubic`, `kolmogorovIntegral`, `normalizedIntegral`, `kolmogorovIntegral_ode`, `kolmogorovIntegral_eq_rpow_normalizedIntegral`, `norm_kolmogorovIntegral_le`, `norm_normalizedIntegral_sub_le`, `deriv_deriv_normalizedIntegral_zero`, `norm_deriv_deriv_normalizedIntegral_le_div`, `kolmogorovMode`, `forcingMode`, `kolmogorovMode_solves_pde` |
| [`Counterexample.lean`](Papers/arxiv_2608_03126/Counterexample.lean) | Section 3 (lines 184–434) | `relCounterexample`, `shiftedMode`, `zeroSourceCoeff`, `momHessian_relCounterexample_axis_apply`, `relCounterexample_theorem_bounds`, `no_momentum_only_linear_schauder`, `forcingMode_spatialHolderSeminorm_asymp`, `lorentzKineticDist`, `lorentzKineticDist_same_time_space_zero`, `lorentzHolderSeminorm_hessian_relCounterexample_ge`, `no_momentum_only_nonlinear_schauder_fixed`, `no_momentum_only_nonlinear_schauder`, `relCounterexample_zero_source`, `tendsto_zeroSourceCoeff_momentumHolderSeminorm` |

## Source-to-Lean Correspondence

| Source item (`0803.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2, lines 75–81: inverse diffeomorphisms $\Phi(p) = p / \langle p \rangle$ and $\Psi(v) = v / \sqrt{1 - \|v\|^2}$ | `CylindersAndHolder.lean` | `MeasureTheory.relativisticVelocity`, `Papers.arxiv_2608_03126.relMomentum`, `relMomentum_relativisticVelocity`, `relativisticVelocity_relMomentum`, `contDiff_relativisticVelocity`, `contDiffOn_relMomentum` |
| Section 2, lines 82–92: kinetic cylinders $\mathcal{Q}_r$ and $L^\infty$, momentum/spatial Hölder norms | `CylindersAndHolder.lean` | `kineticCylinder`, `cylinderLinfNorm`, `momentumHolderSeminorm`, `momentumHolderNorm`, `spatialHolderSeminorm`, `momentumBallLinfNorm`, `momentumBallHolderSeminorm`, `momentumBallHolderNorm` |
| Section 2, `\label{eq:AB-def}` (lines 93–101): $A(p), B(p)$ and $\mathrm{Id} \le A(p) \le 8\mathrm{Id}$ on $B_1$ | `CylindersAndHolder.lean`, `Conjugation.lean` | `coeffA`, `coeffB`, `contDiff_coeffA`, `contDiff_coeffB`, `coeffA_loewner_bounds_ball`, `coeffA_loewner_bounds_unit_ball`, `isUniformlyEllipticCoeffs_coeffAB` |
| Section 2, `\label{lem:conjugation}` (lines 103–171): exact conjugation and HSTT Lemma 6.3 formulas | `Conjugation.lean` | `hsttTildeA_eq_one`, `coeffA_relMomentum_toEuclideanLin`, `inner_coeffA_relMomentum_self`, `trace_coeffA_relMomentum`, `coeffB_relMomentum_eq`, `hsttTildeB_eq_zero`, `relativistic_eq_iff_kolmogorov`, `isRelativisticSolutionOn_of_kolmogorov` |
| Section 2, `\label{rem:direct}` (lines 173–182): direct chain-rule identities | `Conjugation.lean` | `relVelJacobian`, `jacobian_coeffA_mul_transpose`, `relVelCoordHessian`, `jacobian_coeffB_add_trace_coeffA_hessian` |
| Section 3, `\label{eq:rel-fN}` (lines 186–203): $I_N$, $u_N$, $f_N$, $s_N$, and ODE $I_N'' - i N \eta I_N = -1$ | `KolmogorovMode.lean`, `Counterexample.lean` | `kolmogorovIntegral`, `kolmogorovIntegral_ode`, `kolmogorovMode`, `forcingMode`, `kolmogorovMode_solves_pde`, `relCounterexample`, `isRelativisticSolutionOn_relCounterexample` |
| Section 3, `\label{thm:rel-counterexample}` (lines 205–308): bounds along $f_N$ and linear Schauder failure | `KolmogorovMode.lean`, `Counterexample.lean` | `kolmogorovIntegral_eq_rpow_normalizedIntegral`, `norm_kolmogorovIntegral_le`, `norm_deriv_deriv_normalizedIntegral_le_div`, `momHessian_relCounterexample_axis_apply`, `relCounterexample_theorem_bounds`, `no_momentum_only_linear_schauder` |
| Section 3, `\label{rem:consistency}` (lines 310–316): $[s_N]_{C_x^{\alpha/3}(\mathcal{Q}_1)} \asymp N^{\alpha/3}$ | `Counterexample.lean` | `forcingMode_spatialHolderSeminorm_asymp` |
| Section 3, `\label{rem:lorentz}` (lines 318–324): Lorentzian distance and $N^{\alpha/3}$ lower bound | `Counterexample.lean` | `lorentzKineticDist`, `lorentzKineticDist_same_time_space_zero`, `lorentzHolderESeminorm`, `lorentzHolderSeminorm`, `lorentzHolderSeminorm_hessian_relCounterexample_ge` |
| Section 3, `\label{cor:no-momentum-only-nonlinear-control}` (lines 326–377): failure of nonlinear control | `Counterexample.lean` | `shiftedMode`, `no_momentum_only_nonlinear_schauder_fixed`, `no_momentum_only_nonlinear_schauder` |
| Section 3, `\label{prop:rel-zero-source}` (lines 379–434): zero-source variant with $[c_N]_{C_p^\alpha(\mathcal{Q}_1)} \to 0$ | `Counterexample.lean` | `zeroSourceCoeff`, `relCounterexample_zero_source`, `tendsto_zeroSourceCoeff_momentumHolderSeminorm` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_03126'
lake exe axioms --module 'Papers.arxiv_2608_03126'
```
