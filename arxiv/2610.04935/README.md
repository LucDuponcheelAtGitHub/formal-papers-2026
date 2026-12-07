# Normalized Solutions to Critical and Supercritical Schrödinger Equations in a Ball

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.04935v2` (`arXiv:2610.04935v2`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproved
hypotheses.

## Formalization Notes

- **Paper**: Jun Wang and Zhaoyang Yin, *Normalized solutions to critical and supercritical Schrödinger equations in a ball*, `arXiv:2610.04935v2` (`arXiv:2610.04935v2`, `https://arxiv.org/abs/2610.04935`).

None. Every compiled definition, remark, lemma, proposition, and theorem in `nlsballradopen20261003.tex` holds as stated under the paper's standing assumptions and is formalized under standard Lean axioms.

## Source & Attribution

- **Title**: *Normalized solutions to critical and supercritical Schrödinger equations in a ball*
- **Author(s)**: Jun Wang, Zhaoyang Yin
- **Copyright**: Copyright © 2026 Jun Wang, Zhaoyang Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04935 (`arXiv:2610.04935v2` / `arXiv:2610.04935v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, remark, lemma, proposition, and theorem in
`nlsballradopen20261003.tex` is formalized in
`namespace Papers.arxiv_2610_04935` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin N)`,
`Function.IsRadial`, `InnerProductSpace.Laplacian`, `TauCeti.W1p0`, and `Real.besselJOrderReduced`):

- **Problem setup (`Defs.lean`)**: classical radial Dirichlet solutions
  `u ∈ C²(B₁) ∩ C¹(B̄₁) ∩ H₀¹(B₁)` of `-Δu + λu = |u|^(p - 1) u` in `B₁ ⊂ ℝ^N` (`N ≥ 3`) with
  `u = 0` on `∂B₁`, `L²` mass `ballMass u = ∫_{B₁} |u(x)|² dx`, and attainable radial mass sets
  `critRadialAttainableMassSet N` (`ℛ_rad` at `p_c = (N + 2) / (N - 2)`) and
  `radialAttainableMassSet N p` (`ℛ_rad(p)` for `p > p_c`).
- **Radial PDE-to-ODE reduction and multiplier sign (`RadialReduction.lean`)**: radial slice/lift
  `C²` regularity and Euclidean Laplacian formulas across the origin, polar `L²` mass integration,
  equivalence with the weakened one-dimensional profile formulation (`IsOneDimRadialSol`,
  Remark 1.2), radial Nehari and Pohozaev identities, Cauchy uniqueness, strict negativity `λ < 0`
  (Lemma 2.1 and Section 3), and `u(0) ≠ 0`.
- **Singular radial shooting and Bessel oscillation (`RadialShootingODE.lean`,
  `RadialShootingEnergy.lean`, `OscillationAndZeros.lean`)**: global existence, uniqueness, and
  locally uniform `C¹` continuous parameter dependence of the regular singular radial shooting ODE,
  radial energy dissipation and `|y(r)| ≤ |y₀|`, regular radial Bessel profile
  `besselRadialProfile` and zeros `besselPosZero`, Liouville normal-form reduction, Prüfer phase
  oscillation, and ordered `j`-th positive zero stability.
- **Sobolev critical regime (`CriticalFowler.lean`, `CriticalSpectrum.lean`)**: critical Fowler
  transformation and exact zero-mass quotient identity `∫_{B₁} |u|² dx = |𝕊^{N-1}| H(T) / η(T)`
  (Lemma 2.2), uniform quotient bound `0 ≤ H(t) / η(t) ≤ C_N` (Proposition 2.3), uniform critical
  mass bound `thm_main_critical_mass_bound` (Theorem 1.1) and one-dimensional corollary
  `rem_oneDim_critical_mass_bound` (Remark 1.2), critical oscillation (Lemma 2.4), large-`γ` Bessel
  limit `M_j(γ) → 0` (Lemma 2.5), critical attainable mass interval `(0, ρ_rad*)` or `(0, ρ_rad*]`
  (`thm_spectrum_critical_mass_set`, Theorem 1.4), and `N = 3` (`p_c = 5`) nodal witnesses.
- **Sobolev supercritical regime (`SupercriticalEstimates.lean`, `SupercriticalSpectrum.lean`)**:
  nonlinear Helmholtz shooting bijection and unique `(A, j)` representation under `u(0) > 0`,
  uniform Fowler core exchange estimate (Lemma 3.1), outer Liouville energy decay (Lemma 3.2),
  global `min(A, s^(-α))` envelope and uniform `S^(N - 2α)` weighted `L²` integral bound,
  supercritical oscillation (Lemma 3.3), small-amplitude Bessel limit `M_j(A) → 0` as `A → 0⁺`,
  supercritical attainable mass interval `(0, ρ_rad*(p))` or `(0, ρ_rad*(p)]`
  (`thm_superradial_mass_set`, Theorem 1.5), and `N = 3, p = 6` nodal witnesses.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_04935.lean` | Top-level umbrella exporting `Papers.arxiv_2610_04935` |
| `Papers/arxiv_2610_04935/Defs.lean` | Sobolev/Fowler/Liouville exponents, `powerNonlin`, `H₀¹(B₁)`, radial Dirichlet & normalized solution predicates, attainable mass sets |
| `Papers/arxiv_2610_04935/RadialReduction.lean` | Radial slice/lift `C²` calculus, polar mass formula, 1D profile equivalence, Nehari & Pohozaev identities, Cauchy uniqueness, `λ < 0` |
| `Papers/arxiv_2610_04935/RadialShootingODE.lean` | Global even `C²(ℝ)` radial shooting solution, divergence integral formula, Gronwall stability, origin uniqueness |
| `Papers/arxiv_2610_04935/RadialShootingEnergy.lean` | Radial mechanical energy dissipation, `\|y(r)\| ≤ \|y₀\|`, positive zero simplicity, scaling laws, `C¹_loc` parameter continuity |
| `Papers/arxiv_2610_04935/OscillationAndZeros.lean` | Radial Bessel profile `J`, Liouville transform, Prüfer phase oscillation, ordered `j`-th positive zero `nthPosZero` & `C¹_loc` stability |
| `Papers/arxiv_2610_04935/CriticalFowler.lean` | Critical shooting bijection, Fowler energy quotient `H / η`, Lemma 2.2, Proposition 2.3, Theorem 1.1, Remark 1.2 |
| `Papers/arxiv_2610_04935/CriticalSpectrum.lean` | Critical oscillation (Lemma 2.4), mass branches `M_j(γ)`, Bessel scaling & Lemma 2.5, Theorem 1.4, `N = 3` (`p_c = 5`) witnesses |
| `Papers/arxiv_2610_04935/SupercriticalEstimates.lean` | Supercritical shooting bijection, Fowler exchange bound (Lemma 3.1), outer decay (Lemma 3.2), global envelope & weighted `L²` bound |
| `Papers/arxiv_2610_04935/SupercriticalSpectrum.lean` | Supercritical oscillation (Lemma 3.3), unique `(A, j)` parametrization, `A → 0⁺` Bessel limit, Theorem 1.5, `N = 3, p = 6` witnesses |
