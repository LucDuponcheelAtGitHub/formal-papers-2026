# High-Precision Approximation of Riemann Zeros via the Truncated Weil Form

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical identities, operator and matrix equivalences, parity-sector
decompositions, Fourier–Mellin zero-set bridges, sequence-extrapolation theory, perturbation bounds,
and asymptotic series dichotomies in Akiva Groskin's preprint `arXiv:2605.20224v4`.

## Source & Attribution

- **Title**: *High-Precision Approximation of Riemann Zeros via the Truncated Weil Form*
- **Author(s)**: Akiva Groskin
- **Copyright**: Copyright © 2026 Akiva Groskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20224v4 (`arXiv:2605.20224v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

`arXiv:2605.20224v4` is primarily a high-precision computational investigation (`mpmath` /
`python-flint`, working precisions `dps = 80..1000`) of the Connes–van Suijlekom (`CvS`) /
Connes–Consani–Moscovici (`CCM`) trigonometric Galerkin truncation of the Weil quadratic form at
sixteen prime-cutoff parameters `c ∈ {13, …, 67, 100}`, framed by analytical setup, matrix and
integral equivalences, numerical-stability reformulations, sequence-acceleration identities,
perturbation bounds, and asymptotic dichotomies.

- **Formalized scope (under standard Lean axioms)**: Every analytical definition, algebraic and
  integral identity, parity block-diagonalization, Mellin/zero-set equivalence, Aitken `Δ²`
  extrapolation theorem, numerical enclosure of explicit closed-form expressions, eigenvalue and
  eigenvector perturbation bound, multi-zero implicit sensitivity and bound-saturation estimate,
  Brody spacing normalization identity, character-twisted `χ₃ (mod 3)` Galerkin structure, and
  prime-gap power-law convergence/divergence dichotomy in Sections 1–3, 5–8, and 10 is proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or
  external axioms.
- **Out-of-scope empirical computations and external continuum citations**: The external multi-hour
  arbitrary-precision floating-point quadrature and symmetric eigensolver runs deposited on Zenodo
  (Tables 1–16), empirical least-squares regression fits (including the rejected two-parameter and
  log-periodic curve fits), sample principal-component and Kolmogorov–Smirnov statistics, heuristic
  identification of continuum eigenvalues with prolate angular asymptotics, and background continuum
  theorems cited from external works (`CvS` Theorem 6.1 and `CCM` Theorem 1.1) are computational or
  literature-background items outside the deductive scope of this formalization.

## Section-to-Module Mapping

| Paper section(s) | Lean module | Formalized mathematical content |
|:--- |:--- |:--- |
| §2.1–2.3, §2.5, §3.2–3.3, §8.8 | `Papers/arxiv_2605_20224/GalerkinMatrix.lean` | Even and odd archimedean Mellin multipliers via `Complex.digamma`, conjugate symmetry and Legendre duplication relations; three-piece truncated Weil kernel decomposition and composite-cutoff invariance `π(14) = π(13) = 6` with `log 13 < log 14`; `CvS` `ψ`-transform, parametric derivative under the integral sign, symmetric and centrosymmetric `(2N + 1) × (2N + 1)` Galerkin matrix, complex Fourier orthonormal basis on `L²([0, L])`, double-integral convolution identity, exact entrywise equality `ccmGalerkinMatrix = cvsGalerkinMatrix` (`b_n = ψ(n)`, zero sign flip), and cancellation-free half-angle trigonometric kernel with `M`-term Taylor remainder bound (`< 10^{-136}` at `|β| ≤ 10^{-55}`, `M = 5`). |
| §2.4 (Remark 2.1), §3.4, §5.4, §6.6, §7.1, §7.6, §8.3, §8.6–8.7 | `Papers/arxiv_2605_20224/EvenOddSector.lean` | Orthogonal `(2N + 1) × ((N + 1) ⊕ N)` cosine/sine parity transformation `parityOrthogonal`, exact zero-parity-error block diagonalization into `cvsEvenSectorMatrix` and `cvsOddSectorMatrix`, determinant/trace/eigenvector lifting; coincidence vs. separation of `minEigenvalue` and `smallestPosEigenvalue` in positive-definite vs. negative-eigenvalue regimes; Weyl backward-error eigenvalue bound and Davis–Kahan/Parlett `eigengap` eigenvector stability; cumulative weight and `effectiveSupport` (`k_eff`), eigenvector overlap and chordal distance identity; Frobenius-norm, trace, log-determinant, and heat-kernel spectral identities; Brody spacing distribution (`β = 0` Poisson, `β = 1` Wigner GOE, unit mass and unit mean on `(0, ∞)` for all `β ≥ 0`). |
| §8.10, §10 | `Papers/arxiv_2605_20224/Chi3Sector.lean` | Odd primitive quadratic character `χ₃ (mod 3)` (`DirichletCharacter ℝ 3`), `χ₃`-twisted prime-power piece and `CvS` Weil kernel `chi3WeilKernel`, exact parity block-diagonalization, and a simplified `c = 2`, `N = 1` cosine-kernel toy witness (`sectorDichotomyKernel`, contrasted against the positive-definite `untwistedCutoff2Kernel`) illustrating a `PosDef` odd block alongside a single-negative-eigenvalue even block (see Formalization Notes regarding the finite-`T` resolution of the paper's `c = 23, 29` `χ₃` negative eigenvalues in `arXiv:2605.20224v4`). |
| §1, §2.4, §3.5, §8.4 (Heuristic 8.1), §8.7 | `Papers/arxiv_2605_20224/FourierMellinZeros.lean` | Even-sector cosine basis reconstruction `evenSectorFun` on `[0, L]`, `y ↦ L - y` symmetry, complex Fourier bridge, and `L²([0, L])` Parseval isometry; multiplicative profile on `[λ⁻¹, λ]` (`c = λ²`), Fourier–Mellin transform via `mellin`, and exact real-line identity and zero-set equivalence with `evenTestFun` (`F_even`); basis inner-product representation, sharp `v`-Lipschitz continuity, strict `γ`-differentiability, Banach-space implicit-function zero-branch map `implicitZeroMap` with exact sensitivity derivative and operator norm, non-asymptotic mean-value zero-perturbation bound, and bound-saturation / directional-ray multi-zero relative-rate theorems; Montgomery local zero-density rescaling monotonicity, critical-line parameterization link to `RiemannHypothesis`, and concrete `c = 13`, `N = 2` two-zero joint non-vacuity witness. |
| §6.1, §6.4, §6.7, §8.2, §8.9 | `Papers/arxiv_2605_20224/AitkenExtrapolation.lean` | Aitken `Δ²` operator `aitkenTriple`/`aitkenSeq`, exactness on geometric error models, 3-point universality (`∃!`), 4-point over-determination characterization (`Δ₂/Δ₁ = Δ₃/Δ₂ ↔` anchor equality), consecutive overlapping-triple difference and monotone shift laws, and asymptotic superlinear acceleration; Connes §6.4 prolate asymptotic formula, base-10 logarithm decomposition, rigorous enclosure `log₁₀(Connes(log 100)) ∈ (-530.40, -530.36)`, and super-exponential dominance over power laws; algebraic `T`-linearity of the §8.2 Paley–Wiener formula `σ_eff T / (2π)` (withdrawn as a physical mechanism in `arXiv:2605.20224v4`; see Formalization Notes); step-size power-law summability (`α > 1`, including `c₀ = 67, α = 1.48` integral tail bound in `(105, 106)`) vs. divergence (`0 < α ≤ 1`) and unconditional characterization on prime cutoffs via Bertrand's postulate. |

## Formalization Notes

- **Withdrawal of the Paley–Wiener `T`-scaling mechanism (§8.2, `AitkenExtrapolation.lean`)**: The
  definition `paleyWienerExponent` and its linearity lemmas formalize the algebraic expression
  `σ_eff * T / (2 * π)` from §8.2, where `T` is the archimedean integration cutoff (the Galerkin
  interval itself is `[0, L]` with `L = log c`, not `[0, T]`). In the August 2026 revision note of
  `arXiv:2605.20224v4`, the author withdrew this Paley–Wiener `T`-scaling mechanism after the
  pre-registered three-cutoff test at `c = 23` (`T ∈ {400, 800, 1600}`) showed the empirical
  exponent `s` moving by only `0.206`, refuting proportionality in `T` at fixed `c`.
- **Finite-`T` resolution of the `χ₃` even-sector negative eigenvalues and toy-kernel scope (§8.10, `Chi3Sector.lean`)**:
  In the June 2026 revision note and §8.10 of `arXiv:2605.20224v4`, the author resolved the
  apparent positivity breakdown (negative even-sector eigenvalues) observed for `L(s, χ₃)` at
  `c = 23, 29`—as well as for `ζ(s)` at `c = 100`—as artifacts of the finite archimedean
  integration cutoff `T`, which disappear once `T` is increased. Accordingly,
  `sectorDichotomyKernel` in `Papers/arxiv_2605_20224/Chi3Sector.lean` serves as a simplified
  `c = 2`, `N = 1` cosine-kernel toy witness demonstrating the matrix-level coexistence of a
  positive-definite odd block and a negative-eigenvalue even block, rather than asserting
  cutoff-free negativity of the `L(s, χ₃)` Weil form.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2605_20224
```
