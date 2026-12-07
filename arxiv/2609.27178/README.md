# Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of the Christ--Lee Kink

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arXiv:2609.27178v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatizations.

## Source & Attribution

- **Title**: *Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of the Christ--Lee Kink*
- **Author(s)**: Mulyanto, Afif Jalu Pradipta, Ardian Nata Atmaja, Bobby Eka Gunara
- **Copyright**: Copyright © 2026 Mulyanto, Afif Jalu Pradipta, Ardian Nata Atmaja, Bobby Eka Gunara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27178 (`arXiv:2609.27178v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, identities, spectral characterizations, and asymptotic theorems in `arXiv:2609.27178v1` (Sections 2–5 and Appendices A–C) are formalized in Lean 4 inside `namespace Papers.arxiv_2609_27178` and exported via `Papers/arxiv_2609_27178.lean`:

- **Classical Christ–Lee model & two-subkink geometry (Sec. 2)**: potential and vacuum structure, static and `(1+1)`D Euler–Lagrange equations, exact classical mass and its `ε → ∞` and `ε → 0⁺` limits, shifted-field polynomial interactions (`C_3`–`C_6`, `Γ_3`–`Γ_6`), fluctuation operator, and uniform small-`ε` two-subkink decomposition.
- **General-Heun reduction & parity continuum modes (Sec. 3, App. A)**: exact transformation of the kink fluctuation equation to the canonical general-Heun equation on `(-∞, 0]` and explicit even/odd continuum parity bases.
- **Zero mode, bound-state quantization, and exact odd threshold (Sec. 4.1–4.3)**: exact translational zero mode, closed-form `L²` norm `C₀²`, supersymmetric factorization `A† A`, linear stability and simplicity, Jost-basis bound-state quantization (`A_e(σ) = 0`, `A_o(σ) = 0`), exact first odd threshold `ε₁ = √(√3 - 1)` with its bounded non-`L²` threshold solution, and Dorey/Blaschke parameter correspondences.
- **Small-`ε` cavity anatomy, threshold hierarchy, and soft mode (Sec. 4.4)**: central (`1/4`) and outer (`1`) potential plateaux, Dirichlet Prüfer cavity counting law `N_cav(ε) = (2 √3 / π) log(2 / ε) + O(1)`, threshold geometric ratio `exp(-π / (2 √3))`, existence of an infinite decreasing sequence `ε_n → 0⁺` of odd continuum-threshold crossings, and a SUSY Picone–Rayleigh proof of the soft relative-translation odd bound state `ω_rel / m = O(ε)`.
- **Large-`ε` Pöschl–Teller limit & shallow even mode (Sec. 4.5)**: exact Pöschl–Teller Jost solution, `-8 / 5` perturbation integral, and existence and `σ₂ = 4 / (5 ε²) + O(ε⁻⁴)` asymptotics of the shallow even bound state.
- **One-loop quantum kink mass, determinant, benchmarks, and asymptotics (Sec. 5, App. B–C)**: continuum scattering normalization, mode Fourier integration-by-parts identities, finite-mode CCR Bogoliubov diagonalization (`FockSpace N := MvPolynomial (Fin N) ℂ`), discrete trace reduction, DST-I finite-difference discretization, imaginary-frequency half-line Jost determinant `D_ε(ζ)` with Riccati equations and global convergence of `F(ε)`, Alonso–Izquierdo–Mateos-Guilarte heat-kernel conversion, global negativity `F(ε) < 0` (`M_K < M_cl`), exact Pöschl–Teller benchmark `F_PT = 1 / (4 √3) - 3 / (2 π)`, exact first-order coefficient `C_∞ = 1 / (10 √3)` with uniform large-`ε` expansion `F(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)`, uniform vacuum energy density `ℰ(a) = (a - 1 - a log a) / (8 π)` and small-`ε` cavity bulk shift, and the Appendix C `-1 / (32 π T²) ∫ u_ε²` UV tail.

Empirical numerical tables and floating-point plots (`tab:bound`, `tab:thresholds`, `tab:conv`, `tab:det-cross`, `tab:heat-kernel-comparison`, `fig:small-eps-profiles`, `fig:fluctuation-cavity`, `fig:energy`) are numerical illustrations in the source paper rather than mathematical theorems; the underlying analytical formulas, exact benchmark values (`F_PT`, `C_∞`, `ε₁`, `exp(-π / (2 √3))`), and asymptotic laws are proved formally.

## Module Map

| Module | Source Section(s) | Contents |
|---|---|---|
| `Papers/arxiv_2609_27178.lean` | All | Top-level re-export of all paper modules |
| `Papers/arxiv_2609_27178/Defs.lean` | Sec. 2.1–2.3, 3.1 | Potential, vacuum mass, shifted interactions, kink profile, localized well, Heun variables |
| `Papers/arxiv_2609_27178/ClassicalKink.lean` | Sec. 2.1, 2.1.1 | Classical `(1+1)`D EOM, exact mass & limits, uniform two-subkink asymptotics |
| `Papers/arxiv_2609_27178/HeunSpectrum.lean` | Sec. 3.1–3.2, App. A | Canonical general-Heun reduction and even/odd continuum modes |
| `Papers/arxiv_2609_27178/ZeroMode.lean` | Sec. 4.2 | Exact zero mode, analytic norm `C₀²`, SUSY `A† A`, linear stability, simplicity |
| `Papers/arxiv_2609_27178/BoundStates.lean` | Sec. 4.1, 4.3, 4.3.1 | Jost-basis quantization, exact first odd threshold `ε₁ = √(√3 - 1)`, parameter maps |
| `Papers/arxiv_2609_27178/SmallEpsCavity.lean` | Sec. 4.4 | Potential plateaux, cavity counting law, threshold ratio, bound-state multiplicity growth |
| `Papers/arxiv_2609_27178/SmallEpsHierarchy.lean` | Sec. 4.4 | Infinite odd threshold-crossing sequence `ε_n → 0⁺` and Dirichlet crossings |
| `Papers/arxiv_2609_27178/SmallEpsSoftMode.lean` | Sec. 4.4 | SUSY Rayleigh–Picone proof of soft relative-translation mode `ω_rel / m = O(ε)` |
| `Papers/arxiv_2609_27178/LargeEpsShallow.lean` | Sec. 4.5 | Pöschl–Teller limit, `-8 / 5` integral, shallow even bound state `σ₂ = 4 / (5 ε²) + O(ε⁻⁴)` |
| `Papers/arxiv_2609_27178/OneLoopOperators.lean` | Sec. 5.1, 5.3, 5.4.1 | Continuum scattering basis, mode Fourier IBP identities, and spectral energy sectors |
| `Papers/arxiv_2609_27178/OneLoopDiscrete.lean` | Sec. 5.2–5.4.1, App. B–C | Frequency cancellation, CCR Bogoliubov diagonalization, trace reduction, DST-I grid |
| `Papers/arxiv_2609_27178/EuclideanDet.lean` | Sec. 5.4.2, 5.4.4, App. C | Imaginary-frequency Jost determinant `D_ε(ζ)`, Riccati ODEs, convergence, HK conversion |
| `Papers/arxiv_2609_27178/OneLoopBenchmarks.lean` | Sec. 5.4.3–5.4.5, App. C | Global negativity `F(ε) < 0`, `F_PT`, `ℰ(a)`, cavity bulk shift, `M_K < M_cl`, UV tail |
| `Papers/arxiv_2609_27178/OneLoopVariation.lean` | Sec. 5.4.5 | First-order shift `δF^(1) = -1 / (10 √3)`, `C_∞`, exact Pöschl–Teller Riccati IBP |
| `Papers/arxiv_2609_27178/OneLoopAsymptotics.lean` | Sec. 5.4.5 | Uniform large-`ε` expansion `F(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)` |

### Reusable `PaperLib` Modules Added

- `PaperLib.Analysis.SpecialFunctions.Heun` — Canonical general-Heun differential operator and analytic local solutions on `(-∞, 0]`.
- `PaperLib.Analysis.ODE.JostSolution` — Exponentially decaying Jost solutions of 1D Schrödinger equations with integrable potentials.
- `PaperLib.Analysis.ODE.JostBasis` — Complementary growing Jost solutions, Jost basis decomposition, and `L²` characterization.
- `PaperLib.Analysis.ODE.ScatteringAsymptotics` — Oscillatory positive-energy scattering asymptotics and zero-energy threshold boundedness/slope characterizations.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped builds, linters (including axiom auditing), and module-system checks:

```bash
lake build \
  PaperLib.Analysis.SpecialFunctions.Heun \
  PaperLib.Analysis.ODE.JostSolution \
  PaperLib.Analysis.ODE.JostBasis \
  PaperLib.Analysis.ODE.ScatteringAsymptotics
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2609_27178'
```
