# Lean 4 Formalization of `arXiv:2609.14322v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical derivations and formulas in Sections 2–3 of Stepan K. Zhogolev, Mikhail Y. Petrov, Aleksandr O. Makarenko, Mikhail Lapine, and Alexey A. Shcherbakov, *"Efficient calculation of inductive coupling for arrays of wire ring resonators"* (`arXiv:2609.14322v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient calculation of inductive coupling for arrays of wire ring resonators*
- **Author(s)**: Stepan K. Zhogolev, Mikhail Y. Petrov, Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov
- **Copyright**: Copyright © 2026 Stepan K. Zhogolev, Mikhail Y. Petrov, Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14322 (`arXiv:2609.14322v1`); arXiv physics.comp-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Verified source version**: `arXiv:2609.14322v1` (`main.tex`, compiled lines 1–354 up to `\end{document}`; the commented-out Appendix stub at `main.tex:347-349` is excluded).
- **Analytical sections (Sections 2–3, `main.tex:59-244`, plus `scheme.png` and `main.tex:292`)**: Formalized in full under standard Lean axioms, using canonical Euclidean/vector-calculus (`MeasureTheory.Euclid3`, `Vec3C`, `crossVec3C`, `classicalCurlVec3C`), Helmholtz kernel (`TauCeti.outgoingHelmholtzKernel`), Green/Stokes (`TauCeti.Green.green_ac_winding_banach`), parametric Laplacian/integral, and Bessel–Jacobi–Anger (`Real.besselJ`, `Real.integral_jacobiAnger_sub`) APIs.
- **Discrepancies & repairs**: Minor discrepancies in Eq. (14) (`main.tex:181-189`), the intermediate expression for Eq. (16) (`main.tex:223-224`), and the `R = 0`, `a₁ = a₂ > 0` self-inductance remark (`main.tex:165`) are analyzed with explicit formal counterexamples and repairs in [Formalization Notes](#formalization-notes).
- **Non-theorem sections**: Section 1 (motivation and prior literature), Section 4 (numerical integration/automatic-differentiation plots and finite metamaterial cube scattering spectra in Figs. 2–8), and Section 5 (conclusion) contain numerical validation and physical discussion rather than mathematical theorems; the mathematical observation at `main.tex:292` that `ℒ₁^‖(0) = ℒ₁^‖(π) = 0` is proved in `L1Parallel_zero_polar`.

## Module Map

- [../arxiv_2609_14322.lean](Papers/arxiv_2609_14322/) — Umbrella export module importing all formalization leaves.
- [Defs.lean](Papers/arxiv_2609_14322/Defs.lean) — Core Euclidean/complex pairing helpers, `helmholtzGreen`, `fluxKernelF`, `fluxKernelQuasistatic`, `fluxKernelTaylorSum`, `retardedVectorPotential`, `loopMagneticFlux`, `mutualInductanceLoops`, `mutualInductanceDiskFlux`, parallel/orthogonal loop and disk parametrizations (`parallelLoop1`, `parallelLoop2`, `orthoLoop1`, `orthoLoop2`, `parallelDiskMap`, `orthoDiskMap`), double-angle formulas (`mutualInductanceParallel`, `mutualInductanceOrtho`), spherical coordinates, `angularLaplacian`, `atkinsonWilcoxRecurrenceStep`, `L1Parallel`, and `L1Ortho`.
- [VectorPotentialAndStokes.lean](Papers/arxiv_2609_14322/VectorPotentialAndStokes.lean) — Vector Helmholtz PDE (`helmholtz_retardedVectorPotential`), flux-inductance identity (`loopMagneticFlux_eq_mul_mutualInductanceLoops`), pointwise curl (`classicalCurlVec3C_retardedVectorPotential`), flat-disk Stokes' theorem (`mutualInductanceDiskFlux_eq_mutualInductanceLoops`, `mutualInductanceDiskFlux_parallelDisk_eq`, `mutualInductanceDiskFlux_orthoDisk_eq`), and `o(R⁻²)` Taylor expansion of `fluxKernelF` (`fluxKernelTaylorSum_eq`, `fluxKernelF_expansion_isLittleO`) covering Eqs. (1)–(6).
- [LoopInductanceFormulas.lean](Papers/arxiv_2609_14322/LoopInductanceFormulas.lean) — Double-angle reductions (`mutualInductanceLoops_parallelLoop_eq`, `mutualInductanceLoops_orthoLoop_eq`, Eqs. 7–10), exterior `C^∞` regularity and Helmholtz PDE (`helmholtz_mutualInductanceLoops`, `helmholtz_mutualInductanceParallel`, `helmholtz_mutualInductanceOrtho`, Eq. 11 `eq:Helm_L`), `cocompact` decay, concentric orthogonal vanishing (`mutualInductanceOrtho_zero`), zero-thickness parallel kernel and integrand divergence (`not_integrable_parallel_zero_eq_radius`, `not_integrable_parallel_integrand_zero_eq_radius`, `not_integrable_parallel_loops_integrand_zero_eq_radius`), and Eq. (14) `k = 4` parallel-loop convergence refutation (`no_atkinsonWilcox_series_parallel_k4_to_one`).
- [SphericalAtkinsonWilcox.lean](Papers/arxiv_2609_14322/SphericalAtkinsonWilcox.lean) — Spherical-coordinate Laplacian (`laplacian_spherical`, prerequisite for Eq. 13), finite-sum and convergent-series Atkinson–Wilcox recurrence (`helmholtz_atkinsonWilcox_finite_sum`, `helmholtz_atkinsonWilcox_recurrence`, Eq. 13 `eq:Ln_recurrence`), and Eq. (14) counterexamples (`atkinsonWilcoxRecurrenceStep_const_one`, `shifted_monopole_atkinsonWilcox_counterexample`).
- [LoopAtkinsonWilcoxSeries.lean](Papers/arxiv_2609_14322/LoopAtkinsonWilcoxSeries.lean) — Constructive outgoing Atkinson–Wilcox series for bounded `C¹` loops (`exists_atkinsonWilcox_series_mutualInductanceLoops`, `R > 2 * R_b`, Eq. 12 `eq:L_ansatz`), `C^∞` Cauchy-integral coefficient regularity, termwise angular Laplacian convergence, and full instantiation of the forward recurrence Eq. (13) (`eq:Ln_recurrence`).
- [FirstRecurrenceParallel.lean](Papers/arxiv_2609_14322/FirstRecurrenceParallel.lean) — `eq:Rdr_par` planar inner-product identity (`dot_R_delta_r_parallel`), radial/angular Bessel integrals, `eq:L1P` far-field limit (`tendsto_farField_mutualInductanceParallel`), polar vanishing (`L1Parallel_zero_polar`), azimuthal invariance (`mutualInductanceParallel_indep_phi`, `azimuthal_independence_recurrence`, `main.tex:231`), and intermediate missing-`k` verification (`paperEq16MiddleExpr_mul_k`, `paperEq16MiddleExpr_ne_L1Parallel`).
- [FirstRecurrenceOrtho.lean](Papers/arxiv_2609_14322/FirstRecurrenceOrtho.lean) — `eq:L1O` far-field limit (`tendsto_farField_mutualInductanceOrtho`, including degenerate locus `orthoRho ϑ φ = 0`), positivity of `J₁` on `(0, 2]` (`besselJ_one_pos_of_pos_le_two`), and non-vanishing witnesses (`L1Parallel_ne_zero_witness`, `L1Ortho_ne_zero_witness`).
- [MainTheorems.lean](Papers/arxiv_2609_14322/MainTheorems.lean) — End-to-end summary theorems (`magneticCurlFlux_eq_mul_diskFlux`, `retardedFlux_disk_stokes_and_loops`, `atkinsonWilcox_first_coeff_eq_of_tendsto`, `parallelLoop_main_summary`, `orthoLoop_main_summary`, `eq14_and_errata_summary`).
- [Formalization Notes](#formalization-notes) — Statement discrepancies and formal counterexamples.

## Formalization Notes

All formal notes below refer to the compiled LaTeX source `main.tex` of Stepan K. Zhogolev, Mikhail Y. Petrov, Aleksandr O. Makarenko, Mikhail Lapine, and Alexey A. Shcherbakov, *"Efficient calculation of inductive coupling for arrays of wire ring resonators"* (`arXiv:2609.14322v1`), up to `\end{document}` at `main.tex:354`. Every discrepancy statement and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Eq. (14) Growth Rate `|ℒ_n| ~ n` and `kR > 1` Convergence Criterion (`main.tex:181-189`)

- **Source statement (`main.tex:181-189`)**: From the forward recurrence `eq:Ln_recurrence` (`-2in ℒ_{n+1} + n(n-1) ℒ_n + Δ_{ϑ,φ} ℒ_n = 0`), the text writes `|ℒ_n| ~ n` (Eq. 14), `|ℒ_n(ϑ,φ)/(kR)^n| ~ n/(kR)^n` as `n → ∞`, and concludes absolute convergence of `eq:L_ansatz` whenever `kR > 1`.
- **Formal findings**:
  1. Solving `eq:Ln_recurrence` for `ℒ_{n+1}` divides `n(n-1) ℒ_n + Δ_{ϑ,φ} ℒ_n` by `2in`, so individual terms do not generically grow linearly as `|ℒ_n| ~ n`. For the constant mode `ℒ₁(ϑ, φ) = 1`, the recurrence vanishes at the next step:
     - `Papers.arxiv_2609_14322.atkinsonWilcoxRecurrenceStep_const_one` proves `atkinsonWilcoxRecurrenceStep (fun _ _ ↦ 1) 1 ϑ φ = 0`.
  2. For a displaced Helmholtz monopole `u(R) = helmholtzGreen k ‖R - euc3 0 0 d‖` (`d > 0`, `k > 0`), the exact outgoing expansion along `ϑ = 0` (`R > d`) has coefficients `c n = exp (-I * k * d) * k^(n+1) * d^n`, whose norms grow exponentially in `n` (`‖c n‖ = k^(n+1) * d^n`) and whose series diverges at `kR = 2 > 1` whenever `2 ≤ k * d`:
     - `Papers.arxiv_2609_14322.shifted_monopole_atkinsonWilcox_counterexample`.
  3. Even for the paper's parallel circular loops (`a₁ = a₂ = 1`, `μ₀ = 1`) at `k = 4`, no coefficient sequence `c : ℕ → ℂ` satisfies `HasSum (fun n ↦ c n / (4 * R)^(n+1)) (exp (-I * 4 * R) * mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0))` for all `R > 1 / 4` (i.e., `kR > 1`): analytic continuation of the `(4R)⁻¹` series to `Re(R) > 0` conflicts with the logarithmic singularity as `R = x + 2i` with `x → 0+`:
     - `Papers.arxiv_2609_14322.no_atkinsonWilcox_series_parallel_k4_to_one`.
- **Sharp repair**: As already stated in `eq:L_ansatz` (`main.tex:167`), convergence of the Atkinson–Wilcox expansion holds in an exterior geometric region `R > R_b` governed by the source loop dimensions rather than `kR > 1`. In `Papers.arxiv_2609_14322.exists_atkinsonWilcox_series_mutualInductanceLoops` (and specialized in `parallelLoop_main_summary` and `orthoLoop_main_summary`), smooth angular coefficients `ℒ_n` and convergent series are constructed constructively for all bounded `C¹` loops (`‖γ₁‖, ‖γ₂'‖ ≤ R_b`) on `R > 2 * R_b`.

### 2. Missing Factor of `k` in Intermediate Eq. (16) Expression (`main.tex:223-224`)

- **Source statement (`main.tex:222-229`)**: In the derivation of `eq:L1P`, lines 223–224 write an intermediate radial/angular integral (`(μ₀/(4π)) (Δb/R) i k a₁ ∫ r₂ dr₂ ∫ dφ₂ ... ∫ dφ₁ ...`), missing one factor of `k` relative to the final closed form `π μ₀ k a₁ a₂ J₁(k a₁ sin ϑ) J₁(k a₂ sin ϑ)` at `main.tex:226` (the missing `k` originates from integrating `(i k)^{n+1}/n!` into `i k · (r₂ cos φ₂)^n` without retaining the prefactor power).
- **Formal verification**:
  - `Papers.arxiv_2609_14322.paperEq16MiddleExpr_eq` evaluates the literal intermediate expression of `main.tex:223-224` (with `Δb / R = sin ϑ`) to `π μ₀ a₁ a₂ J₁(k a₁ sin ϑ) J₁(k a₂ sin ϑ)`.
  - `Papers.arxiv_2609_14322.paperEq16MiddleExpr_mul_k` proves `(k : ℂ) * paperEq16MiddleExpr μ₀ k a₁ a₂ ϑ = L1Parallel μ₀ k a₁ a₂ ϑ`.
  - `Papers.arxiv_2609_14322.paperEq16MiddleExpr_ne_L1Parallel` exhibits the concrete separation at `μ₀ = 1, k = 2, a₁ = 1, a₂ = 1, ϑ = π / 2`.
  - Meanwhile, the final `eq:L1P` formula (`L1Parallel`, `main.tex:226`) is completely accurate and verified unconditionally in `Papers.arxiv_2609_14322.tendsto_farField_mutualInductanceParallel`.

### 3. Zero-Thickness Self-Inductance Singularity at `R = 0`, `a₁ = a₂ > 0` (`main.tex:165`)

- **Source statement (`main.tex:165`)**: The boundary-condition remark states `L|_{R=0} = L^{(0)}_{12}`, noting it is a constant for parallel loops ("the self-inductance in the case `a₁ = a₂`") and `0` for orthogonal loops, under the zero-thickness wire assumption (`main.tex:62`).
- **Formal verification**:
  - For orthogonal loops (`eq:inductance_rings_O`), `Papers.arxiv_2609_14322.mutualInductanceOrtho_zero` proves `mutualInductanceOrtho μ₀ k a₁ a₂ 0 = 0` unconditionally (and `ortho_radicand_zero_pos_of_abs_ne` confirms non-degenerate separation whenever `|a₁| ≠ |a₂|`).
  - For concentric parallel zero-thickness loops of equal positive radius (`R = 0`, `a₁ = a₂ > 0`), the separation `‖parallelLoop2 a₁ 0 φ₂ - parallelLoop1 a₁ φ₁‖ = 2 a₁ |sin((φ₂ - φ₁)/2)|` vanishes along the diagonal `φ₁ = φ₂`. Three formal theorems prove Lebesgue non-integrability on `[0, 2π] × [0, 2π]`: `Papers.arxiv_2609_14322.not_integrable_parallel_zero_eq_radius` for the unweighted inverse separation `‖r₂ - r₁‖⁻¹`, `Papers.arxiv_2609_14322.not_integrable_parallel_integrand_zero_eq_radius` for the actual double-angle integrand `cos(φ₂ - φ₁) * helmholtzGreen k ‖r₂ - r₁‖` of `mutualInductanceParallel`, and `Papers.arxiv_2609_14322.not_integrable_parallel_loops_integrand_zero_eq_radius` for the `mutualInductanceLoops` integrand `helmholtzGreen k ‖r₂ - r₁‖ * ⟪r₁', r₂'⟫` (logarithmic self-inductance divergence in the thin-wire limit; a finite self-inductance `L^{(0)}_{12}` requires either `|a₁| ≠ |a₂|` or nonzero wire cross-section).
