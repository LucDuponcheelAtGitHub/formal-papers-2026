# Disorder transfer for the critical SK overlap law

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the zero-field Sherrington--Kirkpatrick (SK) disorder comparison and critical overlap universality results from Yan Ru Pei, *"Disorder transfer for the critical SK overlap law"* (`arXiv:2609.14273`).

## Source & Attribution

- **Title**: *Disorder transfer for the critical SK overlap law*
- **Author(s)**: Yan Ru Pei
- **Copyright**: Copyright © 2026 Yan Ru Pei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14273 (`arXiv:2609.14273v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2609.14273` (`sk-note.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Finite-volume SK model & disorder class (`Papers/arxiv_2609_14273/Model.lean`)**: defines the unordered-edge SK Hamiltonian $H_N^J(\sigma) = N^{-1/2} \sum_{i < j} J_{ij} \sigma_i \sigma_j$, Gibbs weights $G_N^J(\sigma)$, $r$-replica expectations $\langle A \rangle_J$, the bounded symmetric variance-one coupling class `IsBoundedSymmetricUnitVar b ν` (instantiated on Rademacher signs, uniform disorder on $[-\sqrt{3}, \sqrt{3}]$, and thinned signs at density $p \in (0, 1]$), the quenched overlap law $\mu_N^J = \langle \delta_{N^{1/3} R_{12}} \rangle_J \in \mathcal{P}_2(\mathbb{R})$, the outer laws $\zeta_N^G, \zeta_N^\nu \in \mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$, and the spin-glass susceptibility $\chi_{\mathrm{SG},N}^J$ and $S_N^J = N^{-1/3} \chi_{\mathrm{SG},N}^J$.
- **Single-edge replica derivatives (`Papers/arxiv_2609_14273/ReplicaDerivatives.lean`)**: proves Chen's replica differentiation identity $g_e^{(k)}(x) = a^k \langle A P_{r,k} \rangle_x$ (`iteratedDeriv_singleEdgeExpect`), Talagrand's relative derivative bound $|g_e^{(k)}(x)| \le a^k D_{r,k} g_e(x)$ (`abs_iteratedDeriv_singleEdgeExpect_le_self`), and the Gibbs density comparison $g_e(x) \le e^{2ra|x-y|} g_e(y)$ (`singleEdgeExpect_le_exp_mul`).
- **Mixture interpolation & Lemma 2.1 (`Papers/arxiv_2609_14273/ReplicaCalculus.lean`)**: establishes the edgewise derivative identity $F_s'(A) = \sum_e \mathbb{E}_{\rho_s}^{(e)}[\mathbb{E}_\nu g_e(X) - \mathbb{E}_\gamma g_e(G)]$ (`hasDerivAt_mixtureExpect`) along $\rho_s = (1 - s)\gamma + s\nu$ and proves Lemma 2.1 (`positive_comparison_mixture`), $e^{-L_{r,b}s} F_0(A) \le F_s(A) \le e^{L_{r,b}s} F_0(A)$ for $A \ge 0$.
- **Multilinear Walsh reduction (`Papers/arxiv_2609_14273/WalshReduction.lean`)**: proves the multilinear expansion $P_{r,4}(b) = \sum_{|B| \in \{2,4\}} c_B \prod_{\ell \in B} b_\ell$ with $\sum_B c_B = 0$ and $\sum_B |c_B| \le D_{r,4}$ (`exists_fourth_poly_coeffs`), the unordered edge sum identity $\sum_{i < j} \prod_{\ell \in B} (\sigma_i^\ell \sigma_j^\ell) = (N^2 R_B^2 - N)/2$ (`sum_edge_prod_eq`), and the replica-independence bound $\langle R_B^2 \rangle \le \langle R_{12}^2 \rangle$ (`replicaExpect_subsetOverlapSq_le`).
- **Fourth-order cancellation & Theorem 1.1 (`Papers/arxiv_2609_14273/Comparison.lean`)**: proves Lemma 3.1 (`summed_fourth_derivative_bound`) and Theorem 1.1 (`finite_volume_comparison`), establishing both $|\mathbb{E}_\nu\langle A\rangle - \mathbb{E}_G\langle A\rangle| \le C_{r,b}\|A\|_\infty(\mathbb{E}_G\langle R_{12}^2\rangle + N^{-1})$ and $e^{-L_{r,b}}\mathbb{E}_G\langle A\rangle \le \mathbb{E}_\nu\langle A\rangle \le e^{L_{r,b}}\mathbb{E}_G\langle A\rangle$.
- **Wasserstein clipping (`Papers/arxiv_2609_14273/Clipping.lean`)**: formalizes the truncation $T_L(x) = \max(-L, \min(x, L))$, pushforward $\mu^L = (T_L)_\# \mu$, and quadratic clipping error $h_L(\mu) = W_2(\mu, \mu^L) = (\int (|x| - L)_+^2 \, \mu(dx))^{1/2}$, proving $1$-Lipschitz continuity of both $\mu \mapsto \mu^L$ and $h_L$.
- **Critical overlap limit transfer & Corollary 1.2 (`Papers/arxiv_2609_14273/CriticalTransfer.lean`)**: proves Corollary 1.2 (`critical_limit_transfer`), transferring the Gaussian convergence hypothesis $\mathcal{W}_2(\zeta_N^G, \zeta_*) \to 0$ in $\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ to $\mathcal{W}_2(\zeta_N^\nu, \zeta_*) \to 0$ for every bounded symmetric variance-one coupling law $\nu$.
- **Susceptibility law & Corollary 5.1 (`Papers/arxiv_2609_14273/Susceptibility.lean`)**: proves $\chi_{\mathrm{SG},N}^J = N \langle R_{12}^2 \rangle_J$ (`spinGlassSusceptibility_eq_mul_twoReplicaOverlapSqExpect`), $S_N^J = \int x^2 \, \mu_N^J(dx)$ (`rescaledSusceptibility_eq_integral_sq`), and Corollary 5.1 (`susceptibility_law_and_moments`), yielding $W_1$ convergence of $\mathrm{Law}_\nu(S_N^J)$ to $\mathrm{Law}(S_*)$ under the Gaussian overlap limit and $W_p$ and $p$-th moment convergence for all finite $p \ge 1$ under a Gaussian exponential moment bound.

## Module Structure

| Module | Paper Section / Results |
|:--- |:--- |
| `Papers/arxiv_2609_14273.lean` | Umbrella module importing all formalization components |
| `Papers/arxiv_2609_14273/Model.lean` | Section 1: SK Hamiltonian, Gibbs measure, coupling laws, $\mu_N^J$, $\zeta_N^G$, $\zeta_N^\nu$, $\chi_{\mathrm{SG},N}^J$, $S_N^J$ |
| `Papers/arxiv_2609_14273/ReplicaDerivatives.lean` | Section 2.1: $P_{r,k}$, $D_{r,k}$, single-edge derivatives, relative derivative & density bounds |
| `Papers/arxiv_2609_14273/ReplicaCalculus.lean` | Section 2.2: mixture interpolation $\rho_s$, derivative identity, Lemma 2.1 (`positive_comparison_mixture`) |
| `Papers/arxiv_2609_14273/WalshReduction.lean` | Section 3: multilinear Walsh reduction of $P_{r,4}$, unordered edge identity, $\langle R_B^2\rangle \le \langle R_{12}^2\rangle$ |
| `Papers/arxiv_2609_14273/Comparison.lean` | Section 3: Lemma 3.1 (`summed_fourth_derivative_bound`), Theorem 1.1 (`finite_volume_comparison`) |
| `Papers/arxiv_2609_14273/Clipping.lean` | Section 4: overlap clipping $T_L$, $\mu^L$, clipping error $h_L(\mu) = W_2(\mu, \mu^L)$ |
| `Papers/arxiv_2609_14273/CriticalTransfer.lean` | Section 4: Corollary 1.2 (`critical_limit_transfer`) in $\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ |
| `Papers/arxiv_2609_14273/Susceptibility.lean` | Section 5: two-replica susceptibility identity, Corollary 5.1 (`susceptibility_law_and_moments`) |
