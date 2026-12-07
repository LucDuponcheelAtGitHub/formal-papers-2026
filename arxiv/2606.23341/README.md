# Partial Observation of Linear Systems with the Mori-Zwanzig Formalism (`arXiv:2606.23341`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Fan Wang, Peter Benner, and Jan Heiland**, *Partial Observation of Linear
Systems with the Mori-Zwanzig Formalism* (`arXiv:2606.23341`, published in
*Proc. Appl. Math. Mech.* **26**(4), 2026, e70222).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Partial Observation of Linear Systems with the Mori-Zwanzig Formalism*
- **Author(s)**: Fan Wang, Peter Benner, Jan Heiland
- **Copyright**: Copyright © 2026 Fan Wang, Peter Benner, Jan Heiland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23341 (`arXiv:2606.23341v2`); DOI: https://doi.org/10.1002/pamm.70222; Proc. Appl. Math. Mech. 26(4) (2026), e70222 (Rank #150)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules under `Papers/arxiv_2606_23341/` are proven in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, and no
external conjecture or conditional hypotheses. All declarations are isolated inside
`namespace Papers.arxiv_2606_23341`.

This formalization covers all compiled mathematical derivations, partitioned linear systems,
illustrative examples, discrete differential operators, and quadrature convergence/error theory in
Sections 2–5:

- **Sections 1 and 6 (`Introduction`, `Conclusions`)** consist of narrative overview and outlook
  prose with no separate formal theorems.
- **Section 2 (`sections/mz_formalism.tex`)**: directional/Fréchet/Hilbert-gradient/coordinate
  Liouville operators along autonomous flows, Koopman semigroup generators, the real Banach-algebra
  Dyson identity, complementary projection splitting `Q = I - P`, the Mori–Zwanzig operator
  identity and time derivative, the Generalized Langevin Equation on real Banach spaces, and a
  non-commuting `2 × 2` matrix witness.
- **Section 3 (`sections/linear_mz.tex`)**: partitioned linear systems on product Banach spaces
  and finite-dimensional block matrices, the Zwanzig coordinate projection `(P f)(x₁, x₂) = f(x₁, 0)`
  and complement `Q f`, the Banach space `((E₁ × E₂) →L[ℝ] F) × F` of continuous affine observables,
  exact closed-form derivation of the Markovian, orthogonal noise, memory kernel
  `K(s) = A₁₂ exp(s A₂₂) A₂₁`, and split memory integral directly from the Section 2 operator GLE,
  variation-of-constants extension to continuous time-dependent forcing, global ODE existence and
  uniqueness, and a non-degenerate `Fin 2 ⊕ Fin 1` witness.
- **Section 4 (`sections/harmonic_oscillator.tex`, compiled lines 1–99)**: the `2 × 2` harmonic
  oscillator block system, unit-frequency identification with the Section 2 `2 × 2` witness, direct
  operator and block-matrix evaluations of the vanishing Markovian term, orthogonal noise `v₀`,
  memory kernel `K(s) = -ω²`, and reduced integro-differential equation `x'(t) = v₀ - ω² ∫₀ᵗ x(t-s) ds`,
  second-order ODE reduction via the Fundamental Theorem of Calculus, explicit trigonometric solution
  and uniqueness for `ω ≠ 0`, plus the degenerate `ω = 0` affine trajectory `x₀ + v₀ t`.
- **Section 5 (`sections/numerical_examples.tex`)**: empirical Python `solve_ivp` RK45 trajectory
  computations and comparison plots (Figures 1–2) lie outside the formal theorems. Instead, the
  formalization proves exact continuous-time well-posedness, subset-partitioned Mori–Zwanzig
  equations, matrix symmetry/positivity properties, exact state-partition cardinalities (modeling
  the lower-left unobserved spatial quadrant `[0, 0.5) × [0, 0.5)` matching Figure 2), asymptotic
  convergence of vector-valued composite trapezoidal quadrature under continuity, and explicit
  $O(h^2)$ ($M t^3 / (12 n^2)$) composite trapezoidal error bounds for $C^2$ forcing (and
  unconditionally for autonomous linear systems). For the damped 5-oscillator chain, where the
  source leaves boundary conditions and forced oscillator selection unspecified, the formal theorems
  remain parametric in the system matrix, forced mask, and phase offsets while explicitly
  instantiating both grounded Dirichlet (`Matrix.poissonTridiag`) and free Neumann
  (`Matrix.neumannLaplacian1D`) stiffness chains.

## Module Overview

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 2 (`mz_formalism.tex`) | `Papers/arxiv_2606_23341/DysonMoriZwanzig.lean` | `Papers.arxiv_2606_23341.liouvilleOp`, `Papers.arxiv_2606_23341.dyson_identity`, `Papers.arxiv_2606_23341.mz_identity`, `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_mz`, `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`, `Papers.arxiv_2606_23341.mzNoiseOp_finTwo` |
| Section 3 (`linear_mz.tex`) | `Papers/arxiv_2606_23341/LinearMoriZwanzig.lean` | `Papers.arxiv_2606_23341.blockLinearCLM`, `Papers.arxiv_2606_23341.zwanzigProj`, `Papers.arxiv_2606_23341.affineLiouvilleCLM`, `Papers.arxiv_2606_23341.affineProjCLM`, `Papers.arxiv_2606_23341.linearMemoryKernel`, `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_split`, `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_timeDep`, `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split`, `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_timeDep` |
| Section 4 (`harmonic_oscillator.tex`) | `Papers/arxiv_2606_23341/HarmonicOscillator.lean` | `Papers.arxiv_2606_23341.harmonicMatrix`, `Papers.arxiv_2606_23341.existsUnique_harmonicODE`, `Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix`, `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced`, `Papers.arxiv_2606_23341.isForcedHarmonicSol_of_mz_integroDiff`, `Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_mz_integroDiff`, `Papers.arxiv_2606_23341.harmonicZeroFreqSol`, `Papers.arxiv_2606_23341.harmonic_mz_witness_two` |
| Section 5 building blocks (`numerical_examples.tex`) | `Papers/arxiv_2606_23341/WaveQuadrature.lean` | `Papers.arxiv_2606_23341.compositeTrapezoidalVec`, `Papers.arxiv_2606_23341.norm_integral_sub_compositeTrapezoidalVec_le`, `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec`, `Papers.arxiv_2606_23341.dampedSecondOrderMatrix`, `Papers.arxiv_2606_23341.periodicChainForcing`, `Papers.arxiv_2606_23341.dirichletLaplacian2D`, `Papers.arxiv_2606_23341.waveFirstOrderMatrix`, `Papers.arxiv_2606_23341.gaussianPulse2D` |
| Section 5 benchmarks (`numerical_examples.tex`) | `Papers/arxiv_2606_23341/NumericalExamples.lean` | `Papers.arxiv_2606_23341.reindexPartitionMatrix`, `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_timeDep_equiv`, `Papers.arxiv_2606_23341.norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le`, `Papers.arxiv_2606_23341.chainDirichletMatrix`, `Papers.arxiv_2606_23341.hasDerivAt_chain_resolved_mz`, `Papers.arxiv_2606_23341.norm_chainMemory_sub_compositeTrapezoidalVec_le`, `Papers.arxiv_2606_23341.waveSpatialPartitionEquiv`, `Papers.arxiv_2606_23341.card_waveObsSpatial`, `Papers.arxiv_2606_23341.hasDerivAt_waveBenchmark_resolved_mz`, `Papers.arxiv_2606_23341.norm_waveMemory_sub_compositeTrapezoidalVec_le` |
| Umbrella export | `Papers/arxiv_2606_23341.lean` | Re-exports all five paper modules |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_23341'
```
