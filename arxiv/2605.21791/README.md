# Completeness of the Klein-Gordon Oscillator Eigenfunctions (`arXiv:2605.21791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Kevin Hernández, *"Completeness of the Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials"* (`arXiv:2605.21791v1`, `iopjournal-template.tex`).

## Source & Attribution

- **Title**: *Completeness of the Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials*
- **Author(s)**: Kevin Hernández
- **Copyright**: Copyright © 2026 Kevin Hernández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21791 (`arXiv:2605.21791v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, spectral differential equations, orthonormality integrals, Hilbert-basis completeness theorems, closure pairings, distributional scaling identities, and degeneracy counts across Sections 1–4 of `arXiv:2605.21791v1` are formalized inside `namespace Papers.arxiv_2605_21791` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and no external axioms.

- **Canonical carriers**: 1D Hermite functions and `HilbertBasis ℕ 𝕜 (Lp 𝕜 2 volume)` from `TauCeti`, generalized Laguerre functions and half-line `HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Set.Ioi 0)))` from [`PaperLib/Analysis/OrthogonalPolynomials/Laguerre/HalfLineBasis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/Laguerre/HalfLineBasis.lean), complex spherical harmonics and `HilbertBasis` of `Lp ℂ 2 (volume : Measure E3).toSphere` from [`PaperLib/Analysis/SpecialFunctions/SphericalHarmonics/HilbertBasis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/SphericalHarmonics/HilbertBasis.lean), `TemperedDistribution` (`𝓢'`), `Distribution` (`𝓓'`), and polar Fubini/Tonelli integration from `TauCeti` and `Mathlib`.
- **Statement discrepancies**: Two sign/shift discrepancies in `arXiv:2605.21791v1` between the factored/quantized equations and the expanded equations/spectra are documented in [Formalization Notes](#formalization-notes), proved with genuine-carrier counterexamples in [`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean), and paired with their sharp repaired equations (`kgoEigenfun1D_ode`, `radial_kgo_ode`, `kgoEigenfun3D_pde`). The spatial eigenfunctions and completeness proofs themselves are unaffected.

## Module Inventory

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2605_21791/Defs.lean) | §§2–3 | Scale `lambda`, exact/paper 1D and 3D spectra, `kgoEigenfun1D`, `feshbachVillarsPhi`/`Chi`, `kgoRadialEigenfun`, `kgoEigenfun3D`, and `card_levelStates` |
| [`OneDim.lean`](Papers/arxiv_2605_21791/OneDim.lean) | §2 | Smoothness, decay, `kgoEigenfun1D_ode`, `harmonicForm_hermiteFunction`, Feshbach–Villars identities, non-relativistic limit `E_n - m → n ω`, `scaleL2Equiv1D`, `kgoHilbertBasis1D`, Hermite & 1D closure, `delta_scaling`, weak-* convergence in `𝓢'(ℝ, ℂ)` |
| [`RadialLaguerre.lean`](Papers/arxiv_2605_21791/RadialLaguerre.lean) | §3 (radial) | Boundary limits, `genLaguerre_kummer_ode`, `quantization_3D`, `radial_kgo_ode`, `radialQuadL2Equiv`, `kgoRadialHilbertBasis`, `laguerre_closure_Ioi`, `delta_quad_scaling`, `radial_closure_Ioi` |
| [`ThreeDim.lean`](Papers/arxiv_2605_21791/ThreeDim.lean) | §3 (full 3D) | Cartesian solid-harmonic factorization, `kgoEigenfun3D_pde`, `L²(ℝ³; ℂ)` membership, `integral_kgoEigenfun3D_mul`, polar Fubini completeness `orthogonal_span_kgoEigenfun3DLp_eq_bot`, `kgoHilbertBasis3D`, iterated 3D closure, `delta_3D_polar_decomp`, weak-* convergence in `𝓢'(ℝ³, ℂ)` |
| [`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean) | §§1–3 notes | Factored vs. reversed-factored operator expansions (`±mω`, `±3mω`), spectrum-shift proofs, and genuine-carrier counterexamples |
| [`../arxiv-2605.21791.lean`](Papers/arxiv_2605_21791/) | §§1–4 | Root public export module |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_21791'
```

## Formalization Notes

All references below are to the compiled text of `iopjournal-template.tex` in `arXiv:2605.21791v1`. Each discrepancy below concerns the operator-ordering convention and zero-point energy shift between the factored/quantized equations and the reported eigenvalues; as Section 4 (lines 620–631) of the paper notes, the spatial eigenfunctions (`\psi_n`, `R_{n_r, \ell}`, `\Psi_{n_r, \ell, m}`), their orthonormality integrals, and all completeness and closure theorems are unaffected.

Every discrepancy is witnessed on genuine mathematical carriers in [`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Operator Ordering in Eqs. (1) and (13)

- **Compiled source location (`arXiv:2605.21791v1`)**:
  - 1D: lines 143–149 (Eq. (1)) and lines 160–164 (Eq. (3)).
  - 3D: lines 310–317 (Eq. (13)) and lines 320–327 (Eq. (14)).
- **Discrepancy**: With $p_x = -i\, d/dx$ and $\mathbf{p} = -i \nabla$, expanding the written left-to-right product $(p_x - i m \omega x)(p_x + i m \omega x) + m^2$ yields
  $$-\frac{d^2}{dx^2} + m^2 \omega^2 x^2 + m \omega + m^2,$$
  with $+m\omega$ rather than $-m\omega$ as written in Eq. (3). Likewise, $(\mathbf{p} - i m \omega \mathbf{r}) \cdot (\mathbf{p} + i m \omega \mathbf{r}) + m^2$ expands to $-\nabla^2 + m^2 \omega^2 r^2 + 3 m \omega + m^2$, with $+3m\omega$ rather than $-3m\omega$ as written in Eq. (14) (this matches the commutator $[\mathbf{p}, \mathbf{r}] = -3i$ stated on line 327, since $+i m \omega [\mathbf{p}, \mathbf{r}] = +3 m \omega$). The $-m\omega$ and $-3m\omega$ expanded equations correspond to the reverse factor order $(p_x + i m \omega x)(p_x - i m \omega x) + m^2$ and $(\mathbf{p} + i m \omega \mathbf{r}) \cdot (\mathbf{p} - i m \omega \mathbf{r}) + m^2$ (the Bruce–Minning ordering producing a non-relativistic-like zero-point shift).
- **Lean counterexamples ([`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean))**:
  - `kgoFactoredOp1D_eq` and `kgoFactoredOp1D_ne_paperExpanded_groundState`: for all $m, \omega > 0$, the smooth $L^2(\mathbb{R}; \mathbb{C})$ ground state $\psi_0(x) = \texttt{kgoEigenfun1D } m\ \omega\ 0\ x$ satisfies $\psi_0(0) \neq 0$ and fails to match the expanded $-m\omega$ operator at $x = 0$.
  - `kgoFactoredOp3D_eq`, `kgoFactoredOp3D_ne_paperExpanded_gaussian`, and `kgoFactoredOp3D_ne_paperExpanded_groundState`: for all $m, \omega > 0$, both the smooth Gaussian ground state at $x = 0$ and $\Psi_{0,0,0} = \texttt{kgoEigenfun3D } m\ \omega\ 0\ 0\ 0$ at $x = e_0 \in \mathbb{R}^3 \setminus \{0\}$ witness the $+3 m \omega$ vs. $-3 m \omega$ difference.
- **Repaired statements**: `kgoReversedFactoredOp1D_eq` and `kgoReversedFactoredOp3D_eq` in [`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean) establish the exact expanded identities for the reversed ordering $(p + i m \omega r)(p - i m \omega r) + m^2$, matching Eqs. (3) and (14).

### 2. Energy-Spectrum Shift in 1D and 3D

- **Compiled source location (`arXiv:2605.21791v1`)**:
  - Introduction line 106: $E_n^2 - m^2 c^4 = 2 m \hbar \omega (2n + 1)$.
  - Section 2: Eq. (4) (lines 171–175), Eq. (5) (line 179), line 183, and the non-relativistic expansion (line 213).
  - Section 3: Eq. (17) (lines 355–358) and Eq. (18) (line 363).
- **Discrepancy**:
  1. In 1D, the dimensionless equation (4), $[-d^2/d\xi^2 + \xi^2 - 1]\psi = \frac{E^2 - m^2}{m \omega}\psi$, is solved by the Hermite functions $h_n(\xi)$ with eigenvalue $2n$ (since $[-d^2/d\xi^2 + \xi^2]h_n = (2n + 1)h_n$), which gives $E_n^2 = m^2 + 2 n m \omega$ (`energySq1D`). Equation (5) instead writes $E_n^2 = m^2 + m \omega (2n + 1)$ (`paperEnergySq1D`, which omits the $-m\omega$ subtraction and corresponds to $E_n \approx m + \frac{\omega}{2}(2n+1)$ on line 213), while line 106 includes an additional factor of $2$, writing $E_n^2 - m^2 = 2 m \omega (2n + 1)$.
  2. In 3D, the quantization condition (17), $(E^2 - m^2 + 3 m \omega)/(2 m \omega) = 2 n_r + \ell + 3/2 = N + 3/2$, gives $E_N^2 = m^2 + 2 m \omega N$ (`energySq3D`), whereas Eq. (18) writes $E_N^2 = m^2 + m \omega (2N + 3)$ (`paperEnergySq3D`), substituting which into Eq. (17) yields $N + 3$ rather than $N + 3/2$.
- **Lean counterexamples ([`Errata.lean`](Papers/arxiv_2605_21791/Errata.lean))**:
  - `paperEnergySq1D_ne_energySq1D`, `paperEnergySq1D_fails_harmonicForm1D`, `introEnergySq1D_ne_energySq1D`, `kgoEigenfun1D_solves_repaired_not_paperEnergy`, and `kgoEigenfun1D_groundState_not_paperEnergy_at_zero` prove that for every $m, \omega > 0$ and every $n \in \mathbb{N}$, `kgoEigenfun1D m ω n` solves Eq. (3) with `energySq1D m ω n` and fails with `paperEnergySq1D m ω n` at a nonvanishing point (explicitly at $x = 0$ for $n = 0$).
  - `paperEnergySq3D_ne_energySq3D`, `paperEnergySq3D_quantization_val`, `paperEnergySq3D_fails_quantization3D`, and `kgoFactoredOp3D_ne_paperExpanded_groundState` prove the 3D $3 m \omega$ shift and failure of Eq. (17) and the ground-state 3D PDE for `paperEnergySq3D`.
- **Repaired statements**: `energySq1D`, `energy1D`, `energySq3D`, `energy3D` in [`Defs.lean`](Papers/arxiv_2605_21791/Defs.lean); `kgoEigenfun1D_ode`, `harmonicForm_hermiteFunction`, `tendsto_energy1D_sub_mass_atTop` in [`OneDim.lean`](Papers/arxiv_2605_21791/OneDim.lean); `quantization_3D`, `radial_kgo_ode` in [`RadialLaguerre.lean`](Papers/arxiv_2605_21791/RadialLaguerre.lean); and `kgoEigenfun3D_pde` in [`ThreeDim.lean`](Papers/arxiv_2605_21791/ThreeDim.lean).
