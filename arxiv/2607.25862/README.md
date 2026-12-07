# The Winding Number at the Critical Hölder Exponent 1/3: Failure of Universal Fourier Summation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rupert L. Frank and Paata Ivanisvili, *"The Winding Number at the Critical Hölder Exponent 1/3: Failure of Universal Fourier Summation"* (`arXiv:2607.25862`, July 28, 2026; compiled TeX source `Brezis_5.6_V4.tex`).

## Source & Attribution

- **Title**: *The Winding Number at the Critical Hölder Exponent 1/3: Failure of Universal Fourier Summation*
- **Author(s)**: Rupert L. Frank, Paata Ivanisvili
- **Copyright**: Copyright © 2026 Rupert L. Frank, Paata Ivanisvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25862 (`arXiv:2607.25862v1`, July 28, 2026); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and proof construction from `Brezis_5.6_V4.tex` is formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_25862` on canonical `Mathlib` and `TauCeti` carriers (`AddCircle (2 * Real.pi)`, `Circle`, `Circle.degree`, `TauCeti.HolderSpace`, Haar measure on `AddCircle`, and `fourierCoeff`).

### Paper Result Coverage

| Paper item | Location | Lean declaration(s) |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm:main`) | Section 1 & Section 4.4 | `no_universal_fourier_summation_holder_third` |
| Remark 1.2(a) | Section 1 | `summable_fourier_degree_summation`, `fourier_degree_summation_char`, `tendsto_process_of_universal_char` |
| Remark 1.2(b) | Section 1 | `memHolder_of_memHolder_third`, `sobolev_kernel_le_of_memHolder_third`, `intervalIntegrable_abs_rpow_of_three_lt`, `sobolev_double_integral_le_of_memHolder_third` |
| Theorem 2.1 (`thm:synthesis`) | Section 2 & Section 2.4 | `small_phase_autocorrelation_synthesis` |
| Lemma 2.2 (`lem:balanced-decomp`) | Section 2.1 | `balanced_atomic_decomposition`, `balancedCoeffLM` |
| Lemma 2.3 (`lem:cubic-atoms`) | Section 2.2 | `cubic_autocorrelation_atom`, `norm_iteratedDeriv_cubicAtomPhase_le`, `abs_cubicAtomCoeff_bounds` |
| Lemma 2.4 (`lem:fifth-order`) | Section 2.3 | `fifth_order_autocorrelation_bound` |
| Lemma 2.5 (`lem:approx-atoms`) | Section 2.3 | `approx_triangle_atom_bound` |
| Proposition 3.1 (`prop:critical-barycenter`) | Section 3 & Section 3.3 | `critical_barycenter` |
| Corollary 3.2 (`cor:barycenter-multiplier`) | Section 3 | `barycenter_multiplier` |
| Lemma 3.3 (`lem:kahane`) | Section 3.1 | `memHolder_kahaneReal`, `kahane_partial_cubic_identity`, `kahane_cubic_identity` |
| Lemma 4.1 (`lem:baire-ball`) | Section 4.2 | `baire_localization` |
| Lemma 4.2 (`lem:translation-averaging`) | Section 4.3 | `translation_averaging_identity` |
| Proposition 4.3 (`prop:s-properties`) | Section 4.3 | `translation_averaged_properties` |

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_25862.lean` | Root umbrella re-exporting all 10 submodules |
| `Papers/arxiv_2607_25862/CircleDegreeHolder.lean` | Torus $\mathbb{T} = \mathrm{AddCircle}(2\pi)$, topological circle degree `circleDeg`, `HolderSpace`, translation invariance, periodic phase composition, and Remark 1.2(b) $C^{0,1/3} \hookrightarrow C^{0,\alpha}, W^{1/p,p}$ embeddings |
| `Papers/arxiv_2607_25862/Autocorrelation.lean` | Complex and imaginary autocorrelation $B_f(t)$, Fourier representation (`eq:B-sine-series`), orthogonality, multiplier quadratic form $Q_q(f)$, and $L^2$-continuity bound |
| `Papers/arxiv_2607_25862/WeightedSineSpace.lean` | Weighted sine Banach space $Y$, zero-slope hyperplane $Y_0$, triangle atoms $E_{r,s}$, balanced tree decomposition (`balanced_atomic_decomposition`, Lemma 2.2) |
| `Papers/arxiv_2607_25862/CubicAutocorrelationAtoms.lean` | Exact cubic atom phases $\phi_{r,s}$, coefficients $\lambda_{r,s}$, $C^k$ bounds, and Lemma 2.3 (`cubic_autocorrelation_atom`) |
| `Papers/arxiv_2607_25862/WeightedFourierPairing.lean` | Integration-by-parts Fourier decay for $C^5$ periodic maps, `autocorrSineElem`, and the weighted sequence space `WeightedFourierSeq` with bilinear energy pairing `energyPairingCLM` |
| `Papers/arxiv_2607_25862/FifthOrderAutocorrelation.lean` | $C^5$ regularity of $\tau \mapsto B_{e^{i\tau\phi_{r,s}}}$ in $Y_0$ and the uniform fifth-order estimate `fifth_order_autocorrelation_bound` (Lemma 2.4) |
| `Papers/arxiv_2607_25862/SmallPhaseSynthesis.lean` | Approximate triangle atoms (`approx_triangle_atom_bound`, Lemma 2.5), Neumann-series inversion of `synthesisOp`, and `small_phase_autocorrelation_synthesis` (Theorem 2.1) |
| `Papers/arxiv_2607_25862/KahaneIdentity.lean` | Kahane's lacunary series $\psi \in C^{0,1/3}(\mathbb{T}; \mathbb{R})$ (`kahaneFun`), finite cubic identity, and Lemma 3.3 (`kahane_cubic_identity`) |
| `Papers/arxiv_2607_25862/CriticalBarycenter.lean` | Smooth even cutoff $\chi$ and periodic cubic target $P$, Proposition 3.1 (`critical_barycenter`), and Corollary 3.2 (`barycenter_multiplier`) |
| `Papers/arxiv_2607_25862/MainTheorem.lean` | Real odd symmetrization (`oddRealMultiplier`), Baire localization (`baire_localization`, Lemma 4.1), translation averaging (`translation_averaging_identity`, Lemma 4.2; `translation_averaged_properties`, Proposition 4.3), Remark 1.2(a), and Theorem 1.1 (`no_universal_fourier_summation_holder_third`) |
| `## Formalization Notes` | Formalization notes report (`None.`) |
