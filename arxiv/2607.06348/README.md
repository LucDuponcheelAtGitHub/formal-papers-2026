# Physics-Informed Neural Embeddings of PDE Solution Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, functional inequalities, PDE stability estimates, and spectral perturbation bounds in *Physics-Informed Neural Embeddings of PDE Solution Families* (`arXiv:2607.06348v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Singular-time `H¹_x` stability inequality near `t = 0` (`paper_NCA.tex`, Section 3.3, lines
   301–328, and Appendix D, lines 1255–1299)**:
   In Appendix D (lines 1257–1270), after applying the spatial Hardy inequality to obtain
   `‖Q_F z‖_{L²(D)} ≤ 4 L ‖∂_x(z / (1 - e^{-t}))‖_{L²(D)}`, the preprint states the singular-time
   stability bound
   ```text
   ‖∂_x(z / (1 - e^{-t}))‖_{L²(D)} ≤ K_{H¹} (√ε + √ε̂),
   ```
   where `z = ψ - ψ̂`, `ε = ‖R(ψ)‖_{L²(D)}²`, `ε̂ = ‖R(ψ̂)‖_{L²(D)}²`, `R(ψ) = ψ_t + ψ ψ_x - ν ψ_{xx}`,
   and `K_{H¹}` depends only on the domain, final time, viscosity, and regularity bounds on `ψ` and
   `ψ̂`.

   On a full space-time cylinder `D = Ω × (0, T)` extending down to `t = 0`, dividing `∂_x z` by
   `1 - e^{-t} ~ t` requires control of an extra time derivative near `t = 0`, which is not
   controlled by the `L²(D)` viscous Burgers residual norm alone. Specifically, on
   `Ω = (0, π)`, `T = 1`, `ν = 1` with `ψ̂ = 0` (`ε̂ = 0`) and
   `ψ_{k,c}(x, t) = c sin(k x) t exp(-k² t)` (`c = k^{-4}`), each `ψ_{k,c}` vanishes on
   `{0, π} × [0, 1] ∪ [0, π] × {0}`, admits the exact hard-enforcement factorization
   `g(x)(1 - e^{-t}) H(x, t)` on `(0, π) × (0, 1)`, and satisfies `‖ψ_{k,c}‖_{C^{2,1}} → 0` as
   `k → ∞`. However, `t / (1 - e^{-t}) ≥ 1` yields
   `‖∂_x(ψ_{k,c} / (1 - e^{-t}))‖_{L²(D)} ≥ √(π / 8) c`, whereas the linear heat operator cancels
   the `k² t` term via `(∂_t - ∂_{xx}) ψ_{k,c} = c sin(k x) exp(-k² t)`, giving
   `√ε(ψ_{k,c}) = ‖R(ψ_{k,c})‖_{L²(D)} ≤ 5 √π c / k` so the ratio grows like `O(k) → ∞`.

   In [`BurgersCounterexample.lean`](Papers/arxiv_2607_06348/BurgersCounterexample.lean),
   [`BurgersStability.lean`](Papers/arxiv_2607_06348/BurgersStability.lean), and
   [`EigenvaluePerturbation.lean`](Papers/arxiv_2607_06348/EigenvaluePerturbation.lean), we formalize:
   - The counterexample family `singularModeCounterexample`, quantitative bounds
     `singularModeCounterexample_quotient_dx_ge` and `singularModeCounterexample_residual_le`, and
     the formal negation `not_singular_time_h1_stability_bound`.
   - The unweighted parabolic `H¹_x` stability estimate on the full cylinder
     `D = (xMin, xMax) × (0, T)` assuming only domain-local `C²` regularity on
     `[xMin, xMax] × [0, T]` (`ContDiffOn ℝ 2`),
     `‖∂_x(ψ - ψ̂)‖_{L²(D)} ≤ K_{H¹} (√ε + √ε̂)` (`burgers_parabolic_h1_stability`), proved from
     first principles via spatial integration by parts and an exponential integrating factor with
     explicit constant `parabolicH1Const ν T M_ψ M_ψhat_x`, together with the resulting
     unconditional quotient and PCA eigenvalue perturbation bounds on every positive-time window
     `D_τ = (xMin, xMax) × (τ, T)` (`0 < τ < T`, with factor `K_{H¹} / (1 - e^{-τ})`:
     `quotientFactor_l2_le_burgers_window` and `eigenvalue_perturbation_bound` for fixed viscosity
     `ν > 0`, and `quotientFactor_l2_le_burgers_window_param` and
     `eigenvalue_perturbation_bound_param` for parametric viscosity `ν(ω) ≥ ν_min > 0` over a
     finite parameter measure space `(Ω, μ_Ω)` matching Appendix D, line 880).
   - The full-cylinder `[0, T]` space-time Hardy bound controlling the singular weight down to
     `t = 0` via the mixed derivative `∂_t ∂_x z`:
     `‖∂_x z / (1 - e^{-t})‖_{L²(D)} ≤ (2 T / (1 - e^{-T})) ‖∂_t ∂_x z‖_{L²(D)}`
     (`time_weighted_dx_l2_le_mixed_deriv`, `quotientFactor_l2_le_full_cylinder_time_hardy`, and
     `eigenvalue_perturbation_bound_full_cylinder_time_hardy`).

2. **Discrete Fourier step weight and shell-power prefactor (`paper_NCA.tex`, Section 3.4, lines
   343–402 and 440–445)**:
   In Section 3.4, the discrete Fourier transform `H̃^i(k, x^ν) = ∑_x e^{-i k x^1} H^i(x^1, x^ν)` is
   written without the Riemann-sum grid step `Δx = 2π / N` needed for the continuous-normalization
   orthogonality relation `∑_{x_l} e^{i x_l (k + k')} = 2π δ_{k, -k'}` at lines 399–401, and the
   displayed expression `P(Q) = ∑_{k ∈ Q} ∑_i H̃^i(k, x^ν) H̃^i(-k, x^ν) = Tr(C^(Q))` at lines
   440–445 omits the outer sample sum `∑_{l=1}^M` over `x_l^ν` and the factor `1 / (2π)` from the
   definition `C^(Q)_{ij} = ∑_{l=1}^M ∑_{k ∈ Q} (1 / (2π)) H̃^i(k, x_l^ν) H̃^j(-k, x_l^ν)` at lines
   389–395. In [`LatentSpectral.lean`](Papers/arxiv_2607_06348/LatentSpectral.lean), `riemannDFT` and `riemannCovariance`
   include the uniform step `2π / N`, `shellCovariance_isHermitian` and
   `shellCovariance_eq_complex_of_neg_mem` confirm real symmetry and exactness of `Complex.re` in
   `shellCovariance` for any symmetric shell `Q = -Q`, and `shellPower_shellCovariance_eq_sum`
   proves the exact identity
   `shellPower (shellCovariance H Q) = ∑ y, ∑ k ∈ Q, ∑ i, (1 / (2π)) ‖riemannDFT H k y i‖²`
   using `riemannDFT_neg_eq_star`.

## Source & Attribution

- **Title**: *Physics-Informed Neural Embeddings of PDE Solution Families*
- **Author(s)**: Raul Jimenez, Svitlana Mayboroda, Pavlos Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez
- **Copyright**: Copyright © 2026 Raul Jimenez, Svitlana Mayboroda, Pavlos Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06348 (`arXiv:2607.06348v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical claims and proofs in Sections 3.2–3.4 and Appendices C–D of `arXiv:2607.06348v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a formal counterexample and repaired positive-time window and full-cylinder space-time Hardy formulations for the singular-time `H¹_x` step in Appendix D (documented in `## Formalization Notes`). Empirical neural-network training experiments, hyperparameters, and numerical benchmark tables in Section 4 and Appendix A are computational experiments rather than mathematical theorems and are outside scope.

## Module Map

- [`Papers/arxiv_2607_06348/LatentSpectral.lean`](Papers/arxiv_2607_06348/LatentSpectral.lean):
  - Hard-enforcement spatial boundary factor `g(x)`, first-order temporal factor `1 - e^{-t}`, second-order wave temporal factor `1 - e^{-t^2}`, multihead neural ansatzes, and exact boundary/initial value and initial time-derivative satisfaction (Section 3.2.2, Appendix C).
  - Linear-head identifiability `H = (W⁻¹ Ŵ) Ĥ`, covariant transformation of sample means and centered latent vectors, empirical covariance congruence `C = A Ĉ Aᵀ`, characteristic polynomial and sorted eigenvalue invariance under orthogonal changes of basis, and equivalence of vanishing Frobenius penalty `‖W Wᵀ - I‖_F^2 + ‖Wᵀ W - I‖_F^2 = 0` with orthogonality (Sections 3.2.2–3.3).
  - Discrete Riemann-sum Fourier transform along the spatial coordinate, conjugate symmetry `H̃^i(-k, y) = conj(H̃^i(k, y))`, Fourier shell inversion, shelled covariance decomposition `C = ∑_Q C^(Q)`, congruence `C^(Q) = A Ĉ^(Q) Aᵀ`, explicit Fourier-mode energy identity `P(Q) = Tr(C^(Q)) = ∑_y ∑_{k ∈ Q} ∑_i (1 / (2π)) ‖H̃^i(k, y)‖²`, and orthogonal invariance of shell power `P(Q)` and spectral weights `ρ_n(Q) = v_nᵀ C^(Q) v_n` with `λ_n = ∑_Q ρ_n(Q)` (Section 3.4).
  - Space-time `L²` inner product evaluation for standing-wave orthonormal Fourier modes (Appendix C).
- [`Papers/arxiv_2607_06348/HardyBound.lean`](Papers/arxiv_2607_06348/HardyBound.lean):
  - Endpoint distance `d(x, ∂Ω) = min(|x - xMin|, |xMax - x|)`, quadratic hard-enforcement lower bound `g(x) ≥ d(x, ∂Ω) / (2L)`, and concavity secant bound `(1 - e^{-T}) t / T ≤ 1 - e^{-t}` (Appendix D).
  - Sharp one-sided and two-endpoint one-dimensional Hardy inequalities `∫_{xMin}^{xMax} (u(x) / d(x, ∂Ω))^2 dx ≤ 4 ∫_{xMin}^{xMax} u'(x)^2 dx` (Appendix D).
  - Continuum `L²(D)` space-time quotient bound `‖Q_F z‖_{L²(D)} ≤ 4 L ‖∂_x(z / (1 - e^{-t}))‖_{L²(D)}` and Euclidean operator-norm latent perturbation bound `‖H - (W⁻¹ Ŵ) Ĥ‖_{L²(D)} ≤ ‖W⁻¹‖₂ ‖Q_F z‖_{L²(D)}` (Appendix D).
- [`Papers/arxiv_2607_06348/BurgersCounterexample.lean`](Papers/arxiv_2607_06348/BurgersCounterexample.lean):
  - Viscous Burgers PDE residual `R(ψ) = ψ_t + ψ ψ_x - ν ψ_{xx}`, squared `L²(D)` residual energy `ε = ‖R(ψ)‖_{L²(D)}²`, and vector-valued `L²` triangle inequality (Section 3.3, Appendix D).
  - Formal counterexample `ψ_{k,c}(x, t) = c sin(k x) t exp(-k^2 t)` refuting the singular-time `H¹_x` bound on `Ω × (0, T)` down to `t = 0` (`not_singular_time_h1_stability_bound`).
- [`Papers/arxiv_2607_06348/BurgersStability.lean`](Papers/arxiv_2607_06348/BurgersStability.lean):
  - First-principles unweighted parabolic `H¹_x` stability estimate `‖∂_x(ψ - ψ̂)‖_{L²((xMin, xMax) × (0, T))} ≤ K_{H¹} (√ε + √ε̂)` with explicit `K_{H¹} = parabolicH1Const ν T M_ψ M_ψhat_x`, unconditional positive-time window quotient bound on `(xMin, xMax) × (τ, T)` (`0 < τ < T`), parametric-viscosity extension over `(Ω, μ_Ω)` (`ν(ω) ≥ ν_min > 0`), and full-cylinder `[0, T]` temporal Hardy bound `‖∂_x z / (1 - e^{-t})‖_{L²(D)} ≤ (2 T / (1 - e^{-T})) ‖∂_t ∂_x z‖_{L²(D)}`.
- [`Papers/arxiv_2607_06348/EigenvaluePerturbation.lean`](Papers/arxiv_2607_06348/EigenvaluePerturbation.lean):
  - Continuum empirical covariance matrix `C_{i j} = ∫ H^i H^j dν`, symmetry, positive semidefiniteness, and congruence identity `A Ĉ Aᵀ = C(A Ĥ)` (Appendix D).
  - Rank-one outer-product operator norm bound `‖u ⊗ v‖₂ ≤ ‖u‖₂ ‖v‖₂` and continuum covariance perturbation inequality `‖C - A Ĉ Aᵀ‖₂ ≤ (‖H‖_{L²(D)} + ‖A Ĥ‖_{L²(D)}) ‖H - A Ĥ‖_{L²(D)}` (Appendix D).
  - Spectral similarity between `A Ĉ Aᵀ` and `Ĉ^{1/2} Aᵀ A Ĉ^{1/2}`, Weyl eigenvalue perturbation bound `|λ_k(A Ĉ Aᵀ) - λ_k(Ĉ)| ≤ ‖Aᵀ A - I‖₂ ‖Ĉ‖₂`, unconditional end-to-end PCA eigenvalue error bounds on positive-time windows `(xMin, xMax) × (τ, T)` (for both fixed `ν > 0` and parametric `ν(ω) ≥ ν_min > 0`) and via full-cylinder space-time Hardy, and a genuine non-zero perturbation instantiation (`W ≠ W_hat`, `z ≠ 0`, `C ≠ C_hat`) on `n = 2`.
