# Mixing Times of Switch Chains via High-Dimensional Expansion (`arXiv:2610.09506v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sawyer Jack Robertson, *"Mixing Times of Switch Chains via High-Dimensional Expansion"* (`arXiv:2610.09506v1`, `v4.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `megatheorem` dependencies.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Mixing Times of Switch Chains via High-Dimensional Expansion*
- **Author(s)**: Sawyer Jack Robertson
- **Copyright**: Copyright © 2026 Sawyer Jack Robertson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09506 (`arXiv:2610.09506v1`, `v4.tex`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and corollary in `v4.tex` (`arXiv:2610.09506v1`) is proved under standard Lean axioms inside `namespace Papers.arxiv_2610_09506`, including all cited results used in the proofs (the Alev–Rao local-to-global spectral product inequality, the Diaconis–Saloff-Coste / Saloff-Coste–Zúñiga random transposition $L^2$ warm-start bound via symmetric-group representation theory and hook-length formulas, Salez's discrete entropy-gap mixing bound, and Hakimi–Havel two-switch irreducibility).

### Main Results

| Source item (`v4.tex`) | Declaration in `Papers.arxiv_2610_09506` | Module |
|:--- |:--- |:--- |
| Conjecture 1.1 (`conj:cdg`, proved) | `cooper_dyer_greenhill` | `RegularSwitchMixing.lean` |
| Theorem 1.2 (`thm:intro-mixing`) | `intro_mixing` | `ClassicalSwitchMixing.lean` |
| Theorem 1.3 (`thm:intro-link-eigenvalue-realization-complex`) | `intro_link_eigenvalue_realization_complex` | `DeepLinkExpansion.lean` |
| Corollary 1.4 (`cor:intro-higher-order-eigenvalue`) | `intro_higher_order_eigenvalue` | `FiniteComparison.lean` |
| Theorem 1.5 (`thm:intro-linear-comparison`) | `intro_linear_comparison` | `SpectralGaps.lean` |
| Theorem 1.6 (`thm:intro-two-edge-eigenvalue`) | `intro_two_edge_eigenvalue` | `SpectralGaps.lean` |
| Corollary 1.7 (`cor:intro-salez-sharp-switch-mixing`) | `intro_salez_sharp_switch_mixing` | `SimplicialMixing.lean` |
| Lemma 2.1 (`lem:weak-triangle-inequality`) | `weak_triangle_inequality` | `EntropyMixing.lean` |
| Lemma 2.2 (`lem:entropy-chain-rule`) | `entropy_chain_rule` | `EntropyMixing.lean` |
| Proposition 2.3 (`prop:up-down-adjoint`) | `SimplicialComplex.up_down_adjoint` | `SimplicialWalks.lean` |
| Theorem 2.4 (`thm:alev-rao`) | `alev_rao_local_to_global` | `LocalToGlobal.lean` |
| Theorem 3.1 (`thm:link-eigenvalue-switch-complex`) | `link_eigenvalue_switch_complex` | `DeepLinkExpansion.lean` |
| Lemma 3.2 (`lem:link-covariance-bound`) | `link_covariance_bound` | `DeepLinkExpansion.lean` |
| Lemma 3.3 (`lem:uniform-projection-lift`) | `uniform_projection_lift` | `ValidPairings.lean` |
| Lemma 3.4 (`lem:single-pair-marginals`) | `single_pair_marginals` | `ValidMarginals.lean` |
| Lemma 3.5 (`lem:gen-lift`) | `gen_lift` | `PairingEnergies.lean` |
| Lemma 3.6 (`lem:increment-lift-f`) | `increment_lift_f` | `PairingEnergies.lean` |
| Lemma 3.7 (`lem:energy-estimate`) | `energy_estimate` | `PairingEnergies.lean` |
| Lemma 3.8 (`lem:invalid-transpositions`) | `invalid_transpositions` | `DeepLinkExpansion.lean` |
| Theorem 4.1 (`thm:two-edge-eigenvalue`) | `two_edge_eigenvalue` | `SpectralGaps.lean` |
| Lemma 4.2 (`lem:dirichlet-energy-decomposition`) | `dirichlet_energy_decomposition_var`, `dirichlet_energy_decomposition_energy` | `LocalToGlobal.lean` |
| Lemma 4.3 (`lem:higher-order-poincare`) | `higher_order_poincare` | `FiniteComparison.lean` |
| Lemma 4.4 (`lem:finite-comparison`) | `finite_comparison` | `FiniteComparison.lean` |
| Lemma 4.5 (`lem:good-restriction-probability`) | `good_restriction_probability` | `ActiveRestriction.lean` |
| Proposition 4.6 (`prop:linear-comparison`) | `linear_comparison` | `SpectralGaps.lean` |
| Theorem 5.1 (`thm:two-edge-mixing`) | `two_edge_mixing` | `SimplicialMixing.lean` |
| Lemma 5.2 (`lem:salez-entropy-gap`) | `salez_entropy_gap` | `EntropyMixing.lean` |
| Proposition 5.3 (`prop:two-edge-entropy-bound`) | `two_edge_entropy_bound` | `SimplicialMixing.lean` |
| Theorem 5.4 (`thm:random-transposition-l2`) | `random_transposition_l2` | `RandomTranspositionsL2.lean` |
| Proposition 6.1 (`prop:classical-simplicial-comparison`) | `classical_simplicial_comparison` | `ClassicalSwitch.lean` |
| Corollary 6.2 (`cor:classical-switch-eigenvalue`) | `classical_switch_eigenvalue` | `ClassicalSwitch.lean` |
| Corollary 6.3 (`cor:classical-switch-mixing`) | `classical_switch_mixing` | `ClassicalSwitchMixing.lean` |

### Module Architecture

- `MarkovSpectral.lean`: Reversible Markov operators, $\ell^2(\pi)$ inner products, Dirichlet forms, variational spectral-gap characterizations, and positive semidefinite kernels.
- `EntropyMixing.lean`: Discrete relative entropy, the weak triangle inequality, the Markov chain rule for KL divergence, total variation mixing times, and Salez's entropy-gap mixing bound.
- `SimplicialWalks.lean`: Finite pure simplicial complexes, links, induced face distributions $\pi_j$, up/down operators and their adjointness, down-$k$-up-$k$ walks $\mathbf{P}_k$, and link walks $\mathbf{P}^{(\sigma)}$.
- `LocalToGlobal.lean`: Conditional variance and Dirichlet energy decompositions across link slices, together with the Alev–Rao local-to-global spectral product theorem.
- `SwitchComplex.lean`: Graphical degree sequences (`SimpleGraph.IsGraphical`), the switch complex $\mathcal{R}_{\mathbf{d}}$, residual stub spaces, stub pairings, symmetric-group action, and unrestricted pairing marginals.
- `ValidPairings.lean`: Valid stub pairings $\mathcal{Q}$, the projection map $\Phi : \mathcal{Q} \to \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$, fiber cardinality $\prod_v d_v^{\mathrm{res}}(\sigma)!$, and the lift operator $\mathbf{T}$.
- `ValidMarginals.lean`: Six-stub swap involutions on $\mathcal{Q}$ and upper bounds on single-pair and two-pair valid marginals.
- `PairingEnergies.lean`: Transposition Laplacian on pairings, generator action on lifted functions, centered stub-increment formulas, and comparison between link Dirichlet energy and valid-pairing transposition energy.
- `RandomTranspositionsL2.lean`: Irreducible character diagonalization of the random transposition walk on $\mathfrak{S}_n$, Young diagram hook-length multiplicity bounds, and the $O(n \log n)$ $L^2$ mixing bound.
- `DeepLinkExpansion.lean`: Invalid transposition counts, the bootstrap bound on $\mathrm{Var}_{\nu_\sigma}(\mathbf{T}f)$, and deep link spectral expansion $\lambda_2(\mathbf{P}^{(\sigma)}) \le C \Delta^2 k^{-3/2}$.
- `FiniteComparison.lean`: Higher-order Poincaré inequalities via Alev–Rao, completion-count bounds, two-switch overlap increments, and finite block Dirichlet energy comparison.
- `ActiveRestriction.lean`: Bounded-degree Poincaré inequality for active link graphs and concentration of active-vertex degrees under random face restrictions.
- `SpectralGaps.lean`: Linear $O(k)$ Dirichlet energy comparison between $\mathbf{P}_k$ and $\mathbf{P}_2$, and the sharp spectral gap $\Theta(1/m)$ of $\mathbf{P}_2$.
- `PairingResampling.lean`: Pushforward KL data-processing inequality, pairing two-pair resampling kernel $\mathbf{K}$ and lazy family $\mathbf{K}_\alpha$, equivariant projection from lazy random transpositions on $\mathfrak{S}_{2m}$, and $L^2$ warm-start bounds.
- `LiftedPairingWalk.lean`: Irreducibility from positive spectral gap, invalid resampling mass bound, lifted valid pairing walk $\widehat{\mathbf{P}}$, and $s$-step fiber projection onto $\mathbf{P}_2^s$.
- `SimplicialMixing.lean`: One-step and path KL bounds for $\widehat{\mathbf{P}}$ against $\mathbf{K}$, relative-entropy decay of $\mathbf{P}_2$, and $O(\Delta^2 m \log m)$ mixing of $\mathbf{P}_2$.
- `ClassicalSwitch.lean`: Disjoint edge-pair counts $a = \binom{m}{2} - \sum_v \binom{d_v}{2}$, the classical switch chain $\mathbf{S}$ and its `SimpleGraph.edgeSwitch` bridge, simplicial-to-classical energy and spectral-gap comparisons, and two-sided $\lambda_2(\mathbf{S})$ bounds.
- `ClassicalSwitchMixing.lean`: Calibrated lazy rejection walk $\widehat{\mathbf{S}}$, fiber projection onto $\mathbf{S}$, one-step diagonal KL bound, and $O(\Delta^2 m \log m)$ mixing of $\mathbf{S}$.
- `RegularSwitchMixing.lean`: Unconditional Hakimi–Havel two-switch connectivity and irreducibility of $\mathbf{S}$, resolution of the Cooper–Dyer–Greenhill conjecture for all $r$-regular graphs ($r \ge 3$), and explicit $1$-regular and $3$-regular non-vacuity witnesses.
