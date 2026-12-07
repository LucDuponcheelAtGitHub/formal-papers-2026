# Non-Intrusive Balancing for Data-Driven Model Reduction with Oblique Projections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, derivations, and algorithmic
identities in Alberto Padovan, *"Non-Intrusive Balancing for Data-Driven Model Reduction with
Oblique Projections"*, `arXiv:2610.15219v1` (2026).

## Formalization Notes

- **Paper**: Alberto Padovan, *"Non-Intrusive Balancing for Data-Driven Model Reduction with Oblique Projections"*, `arXiv:2610.15219v1` (2026).

None.

## Source & Attribution

- **Title**: *Non-Intrusive Balancing for Data-Driven Model Reduction with Oblique Projections*
- **Author(s)**: Alberto Padovan
- **Copyright**: Copyright © 2026 Alberto Padovan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15219 (`arXiv:2610.15219v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2610_15219` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
conjecture or preprint hypotheses.

Every mathematical definition, theorem, proof, and analytical claim of the manuscript is
formalized:

- **Section 2 (`ObliqueProjectors.lean`)**: linear encoder `Ψᵀ` and decoder `Φ (Ψᵀ Φ)⁻¹`,
  rank-`r` oblique projection `ℙ = Φ (Ψᵀ Φ)⁻¹ Ψᵀ`, left-inverse and idempotence identities,
  characterization of orthogonal/Galerkin projections (`ℙ` symmetric iff `range Ψ = range Φ`),
  Petrov–Galerkin ODE trajectory equivalence, and Definition 1 for unweighted and `S`-weighted
  largest principal angles (`sin θ_max(M, N) = ‖(I - ℙ_M) N (Nᵀ N)⁻¹/²‖`).
- **Subsection 2.1.1 & Appendix A (`LinearGramians.lean`, `BalancingBounds.lean`)**: infinite-time
  Hurwitz reachability and observability Gramians (`W_R`, `W_O`), output Gramian compression
  `G = X₀ᵀ W_O X₀`, projected observability Gramian `W̃_O = ℙ_{X₀} W_O ℙ_{X₀}` and Cholesky
  factorizations, factorized balanced trial and test matrices `Φ = X V_r Σ_r⁻¹/²` and
  `Ψ = Y U_r Σ_r⁻¹/²` (`Ψᵀ Φ = I_r`, `Ψᵀ W_R Ψ = Σ_r`, `Φᵀ W_O Φ = Σ_r`), residual Wedin's `sin θ`
  bound, **Theorem 1** (Weyl Hankel singular-value perturbation bound `|σ_k(H̃) - σ_k(H)| ≤ δ_O δ_R`
  and Gramian-weighted trial/test subspace angle identities and bounds
  `sin θ_max^{W_R⁻¹}(Φ, Φ̃) = sin θ_max^{W_R}(Ψ, Ψ̃) = sin θ_max(V_r, Ṽ_r) ≤ ε⁻¹ δ_O δ_R`), exact
  Balanced Truncation oblique projector recovery when `δ_R = 0` or `δ_O = 0`, and the encoder
  minimum-energy dual norm identity `‖ψ̃‖_{W_R} = max_{‖x‖_{W_R⁻¹} ≤ 1} ψ̃ᵀ x`.
- **Subsections 2.1.1–2.1.3 (`MinimaxSampling.lean`)**: **Theorem 2** proving minimax optimality of
  the dominant `ℓ`-dimensional eigenspace of `W_R` (`min_{rank(X₀) ≤ ℓ} sup_{W_O ∈ O_γ} ‖H - H̃‖ =
  γ¹/² λ_{ℓ+1}¹/²`), nonlinear empirical reachability and projected observability Gramians with
  linear LTI recovery and full-basis (`X₀ = I`) recovery, discrete quadrature factorizations of
  `W_R` and `W̃_O`, and Algorithm 1 checkpoint windowing with exactness for linear FOM trajectories
  and a concrete nonlinear counterexample showing non-invariance for nonlinear dynamics.
- **Subsection 2.2 & Section 3.1 (`OperatorInference.lean`)**: weighted and Tikhonov-regularized
  Operator Inference least-squares objectives, exact recovery of Petrov–Galerkin reduced operators
  under reprojection `ż = Ψᵀ f(ℙ x, u)`, GasOpInf skew-dissipative parameterization (`Q̃ = Q⁻¹ Q⁻ᵀ`,
  `A_r = (K - Kᵀ - R⁻¹ R⁻ᵀ) Q̃`, `H_{r,k} = (S_k - S_kᵀ) Q̃`) and continuous-time Lyapunov global
  exponential and asymptotic stability of the unforced quadratic ROM, and phase-rotation (`q ↦
  e^{iθ} q`) equivariant balanced mode pairing with equal singular values and identical pointwise
  spatial magnitudes for the discretized complex Ginzburg–Landau system.

Numerical simulation plots, finite-difference/immersed-boundary CFD solver runs, and GPU wall-clock
benchmark tables in Section 3 (Figures 2–8 and Tables 1–2 for the 256-node CGL grid, 2D NACA 0012
airfoil at `Re = 600`, and 3D finite wing at `Re = 1000`) are empirical computational experiments
rather than theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2610.15219/ObliqueProjectors.lean` | Oblique projections, Petrov–Galerkin ROM equivalence, orthogonal projectors, Definition 1 principal angles |
| `Papers/arxiv-2610.15219/LinearGramians.lean` | Hurwitz LTI Gramians, output Gramian compression, Cholesky factors, factorized balanced bases |
| `Papers/arxiv-2610.15219/BalancingBounds.lean` | Residual Wedin bound, Theorem 1 (`thm:balanced_truncation_bounds`), exact BT recovery, dual norm identity |
| `Papers/arxiv-2610.15219/MinimaxSampling.lean` | Theorem 2 (`thm:minimax`), nonlinear empirical Gramians, quadrature factors, checkpoint windowing |
| `Papers/arxiv-2610.15219/OperatorInference.lean` | Operator Inference reprojection recovery, GasOpInf Lyapunov global stability, CGL equivariant mode pairing |
| `Papers/arxiv-2610.15219.lean` | Root umbrella re-exporting all modules |
