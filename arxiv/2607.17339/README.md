# Formalization of *Koopman-based stability analysis of differential-algebraic equations with applications to frictional multibody systems* (`arXiv:2607.17339`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, and theorems in
Alexander Schütz, Fabia Bayer, and Remco I. Leine, *"Koopman-based stability analysis of
differential-algebraic equations with applications to frictional multibody systems"*
(`arXiv:2607.17339`).

## Source & Attribution

- **Title**: *Koopman-based stability analysis of differential-algebraic equations with applications to frictional multibody systems*
- **Author(s)**: Alexander Schütz, Fabia Bayer, Remco I. Leine
- **Copyright**: Copyright © 2026 Alexander Schütz, Fabia Bayer, Remco I. Leine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17339v1 (`arXiv:2607.17339v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Statement repairs and notation notes**: Two compiled statement discrepancies in the preprint
  (`main.tex:215–217` Kronecker dimension of $\mathbf{D} \otimes \mathbf{A}$ and `main.tex:538`
  evaluating $\exp(\bar{\mathbf{A}}^D \bar{\mathbf{H}} T)$ at fixed period $T$ instead of time
  $t$) are proved false via explicit counterexamples and repaired cleanly across all downstream
  results; see [Formalization Notes](#formalization-notes). Two minor typographical slips in the preprint
  (`main.tex:336` writing $\boldsymbol{\Psi}(t)\boldsymbol{\Psi}(t_0)^{-1}$ when referring to the
  monodromy block $\boldsymbol{\Psi}(T)\boldsymbol{\Psi}(0)^{-1}$, and `main.tex:1131` referring to
  $\mathbf{B}$ instead of $\mathbf{Q}$ in the proof of Appendix A Lemma 2) are quietly aligned
  with the intended objects in the formalization.
- **Numerical experiments & future-work remarks**: Empirical `MATLAB` `fsolve` computations,
  AFT/FFT sampling benchmarks, Drazin eigenvalue-sorting tolerances, switch-model numerical
  simulations, and open theoretical remarks (such as the $N \to \infty$ convergence conjecture at
  `main.tex:565–568` and variable-dimension nonsmooth switching-index extensions at
  `main.tex:884–886, 1040, 1049`) lie outside the analytical theorem formalization.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2607_17339`)

| Module | Paper Section | Mathematical Content |
| :--- | :--- | :--- |
| [Papers/arxiv-2607.17339.lean](Papers/arxiv_2607_17339/) | Root export | Public umbrella re-exporting Sections 2–5 and Appendix A |
| [MultibodyDAE.lean](Papers/arxiv_2607_17339/MultibodyDAE.lean) | Section 2 | Second-order constrained multibody DAEs, first-order reduction `A *ᵥ ẋ = f(t, x)`, rank `2f = n - c`, periodicity, set-valued Coulomb law `-λ_T ∈ μ λ_N Sgn(γ_T)` vs. proximal equation and smoothed `tanh` comparison |
| [HarmonicOperators.lean](Papers/arxiv_2607_17339/HarmonicOperators.lean) | Section 3 (part 1) | `T`-periodic and subharmonic DAE solutions, truncated Fourier synthesis `ℱ⁻¹` and analysis `ℱ`, complex/real HBM linear equivalence, self-adjoint orthogonal projection `ℱ⁻¹ ∘ ℱ` |
| [HarmonicBalance.lean](Papers/arxiv_2607_17339/HarmonicBalance.lean) | Section 3 (part 2) | HBM time/frequency residuals, Kronecker erratum disproof & repair (`diag(-iN,…,iN) ⊗ A`), truncated Hill matrix, Fréchet derivative `hasFDerivAt_hbmResidual`, `6 × 6` singular-DAE witness |
| [FloquetODE.lean](Papers/arxiv_2607_17339/FloquetODE.lean) | Section 4.1 | Linear time-periodic ODE propagator, Liouville invertibility, nonzero multipliers, `i k ω` exponent shift symmetry, semi-simple Floquet form solutions, asymptotic stability |
| [FloquetDAE.lean](Papers/arxiv_2607_17339/FloquetDAE.lean) | Section 4.2 | Linear time-periodic DAE solution space `𝒜(t)`, admissible projection `P(t)`, forward fundamental matrix `Φ(t, t₀)`, monodromy spectrum factorization (`r` Floquet + `n - r` zero projection multipliers), stability |
| [FloquetForm.lean](Papers/arxiv_2607_17339/FloquetForm.lean) | Appendix A | First-principles DAE period-shift law, matrix logarithm Floquet theorem (Lemma 1), Floquet form solutions (Lemma 2), distinct-eigenvalue spanning, `n = 3, r = 2` witness |
| [KoopmanHillDAE.lean](Papers/arxiv_2607_17339/KoopmanHillDAE.lean) | Sections 4.3–4.4 | Bi-infinite and truncated generalized Hill eigenvalue problems, Koopman observable space, lifted LTI DAE equivalence, pencil preconditioning, ordered-Schur Drazin decomposition, `koopmanHillTrajectory` / `koopmanHillMonodromy` (exact ODE and LTI-DAE recovery), `main.tex:538` disproof |
| [PendulumExample.lean](Papers/arxiv_2607_17339/PendulumExample.lean) | Section 5.1 | Forced damped pendulum: minimal ODE vs. index-3 Cartesian DAE equivalence, `rank = 4`, Jacobian & admissible subspace (`r = 2`), equilibrium monodromy (`rootMultiplicity 0 = 3`), `O(|φ|^4)` Duffing error bound |
| [OscillatorExample.lean](Papers/arxiv_2607_17339/OscillatorExample.lean) | Section 5.2 (part 1) | Forced two-body frictional oscillator: Table 1 Cases A & B, `4`-state ODE + proximal Coulomb DAE (`rank = 4`), Coulomb inclusion equivalence, sticking-phase `[-9, 9]` vs. smoothed `tanh` ODE separation |
| [OscillatorLockedLimit.lean](Papers/arxiv_2607_17339/OscillatorLockedLimit.lean) | Section 5.2 (part 2) | Bilateral index-2 sticking limit (`μ → ∞`, `v₂ = 0`), `3`-dimensional admissible subspace, exact `λ₃ = 1` Floquet multiplier and `rootMultiplicity 0 = 2`, lifted pencil regularity (`a > 0`), exact Koopman–Hill monodromy recovery, fundamental strip theorem |

### Reusable Mathematical Infrastructure (`PaperLib`)

| Module | Domain | Content |
| :--- | :--- | :--- |
| `PaperLib.Analysis.ODE.LinearDAE` | LTI DAEs | Campbell–Meyer–Rose generalized matrix exponential `Matrix.campbellExp`, global solution existence/uniqueness, pencil preconditioning (`eq_campbellExp_mulVec_of_pencil`) |
| `PaperLib.RingTheory.GeneralizedInverse.BlockSchur` | Drazin Inverses | Pencil left-preconditioning commutativity, block-diagonal/triangular core–nilpotent Drazin inverse formulas, complex ordered-Schur decomposition (`Matrix.exists_coreNilpotent_schur_complex`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_17339'
lake exe axioms --module 'Papers.arxiv_2607_17339'
```

## Formalization Notes

This section records compiled mathematical statement discrepancies identified while formalizing
Alexander Schütz, Fabia Bayer, and Remco I. Leine, *"Koopman-based stability analysis of
differential-algebraic equations with applications to frictional multibody systems"*
(`arXiv:2607.17339v1`, `main.tex`). Each item below is accompanied
by a machine-checked counterexample/disproof theorem and its repaired downstream formulation under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 3 — Kronecker Dimension Mismatch in the HBM Equation (`main.tex:215–217`, Eq. (17))

- **Compiled statement**: Equation (17) writes the harmonic balance residual for
  $\mathbf{X} \in \mathbb{C}^{n(2N+1)}$ and $\mathbf{A} \in \mathbb{R}^{n \times n}$ as
  $$
  \mathbf{R}(\mathbf{X}) = \mathcal{F}\mathbf{f}(t, \mathcal{F}^{-1}(\mathbf{X}, t)) - \omega (\mathbf{D} \otimes \mathbf{A}) \mathbf{X} = \mathbf{0},
  \qquad \mathbf{D} := \mathrm{diag}(-\mathrm{i}N, \dots, \mathrm{i}N) \otimes \mathbf{I}.
  $$
- **Discrepancy**: Because $\mathbf{D} \in \mathbb{C}^{n(2N+1) \times n(2N+1)}$ already includes
  the $n \times n$ identity factor $\mathbf{I}_n$, taking a second Kronecker product
  $\mathbf{D} \otimes \mathbf{A}$ yields a square matrix of size $n^2(2N+1) \times n^2(2N+1)$,
  whose dimension mismatches $\mathbf{X} \in \mathbb{C}^{n(2N+1)}$ for every $n \ge 2$.
- **Formalized counterexample**: `Papers.arxiv_2607_17339.card_erratum_kronecker_ne`
  (`Papers/arxiv-2607.17339/HarmonicBalance.lean`) proves that for every finite index type
  $\iota$ with $|\iota| \ge 2$ and every $N \in \mathbb{N}$,
  $|\mathrm{Fin}(2N+1) \times \iota \times \iota| \neq |\mathrm{Fin}(2N+1) \times \iota|$
  (e.g. $12 \neq 6$ for $n = 2, N = 1$ in `witness_hbm_singular_dae`).
- **Repair & downstream preservation**: Replacing $\mathbf{D} \otimes \mathbf{A}$ with
  $\mathrm{diag}(-\mathrm{i}N, \dots, \mathrm{i}N) \otimes \mathbf{A} = (\mathbf{I}_{2N+1} \otimes \mathbf{A})\mathbf{D}$
  (`Papers.arxiv_2607_17339.erratum_kronecker_resolution` and `Papers.arxiv_2607_17339.hbmResidual`)
  restores dimension $n(2N+1)$, gives the exact Galerkin relation
  `hbmResidual_eq_fourierAnalysis_hbmTimeResidual`, and yields the Fréchet derivative
  `hasFDerivAt_hbmResidual` / `hbm_jacobian_eq_truncatedHillMatrix` matching the truncated Hill
  matrix in Eq. (18).

### 2. Section 4.4 — Fixed Period $T$ in the Koopman–Hill Trajectory Formula (`main.tex:538`, Eq. (55))

- **Compiled statement**: Equation (55) states the approximate solution
  formula for $\mathbf{y}(t)$ of the linear time-periodic DAE as
  $$
  \mathbf{y}(t) \approx \mathbf{C}_N \exp\left(\bar{\mathbf{A}}^D \bar{\mathbf{H}} T\right) \bar{\mathbf{A}}^D \bar{\mathbf{A}} \mathbf{W}_N \mathbf{y}_0.
  $$
- **Discrepancy**: The exponential factor is evaluated at the fixed period $T$ instead of the time
  variable $t$. Consequently, the right-hand side is constant in $t$ and equals the monodromy
  formula (57) ($\boldsymbol{\Phi}_{TN}\mathbf{y}_0$) rather than
  approximating $\mathbf{y}(t)$, and at $t = 0$ it disagrees with the initial admissible-subspace
  projection $\mathbf{P}(0)\mathbf{y}_0 \approx \mathbf{C}_N \bar{\mathbf{A}}^D \bar{\mathbf{A}} \mathbf{W}_N \mathbf{y}_0$
  (`main.tex:543`).
- **Formalized counterexample**: `Papers.arxiv_2607_17339.erratum_kh_trajectory_time_ne_period`
  (`Papers/arxiv-2607.17339/KoopmanHillDAE.lean`) proves that for the $2 \times 2$ singular LTI
  DAE (`witnessKH_A = diag(1, 0)`, `witnessKH_J = [[-1, 0], [2, -1]]`) with regular lifted pencil
  at $a = 2$, any $T > 0$, and any harmonic order $N \in \mathbb{N}$, evaluating the time-dependent
  trajectory operator `koopmanHillTrajectory` at $t = 0$ yields `koopmanHillProj0` ($[[1, 0], [2, 0]]$),
  whose action on $\mathbf{y}_0 = (1, 0)^T$ differs strictly from `koopmanHillMonodromy`
  ($e^{-T} [[1, 0], [2, 0]]$).
- **Repair & downstream preservation**: Evaluating the generalized matrix exponential at $t$
  (`Papers.arxiv_2607_17339.koopmanHillTrajectory`) yields a lifted trajectory solving the
  truncated LTI DAE (`lifted_trajectory_solves_and_projects`), recovers `koopmanHillProj0` at
  $t = 0$ (`koopmanHillTrajectory_zero`), and specializes at $t = T$ to the main monodromy formula
  `koopmanHillMonodromy` (Eq. (57)) and all Section 4–5 results.
