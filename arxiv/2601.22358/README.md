# Capacity of Two-User Wireless Systems Aided by Movable Signals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matteo Nerini and Bruno Clerckx, *Capacity of Two-User Wireless Systems Aided by Movable Signals* (`arXiv:2601.22358v2`), placed inside `namespace Papers.arxiv_2601_22358` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled mathematical definitions, derivations, capacity-region characterizations, and constrained frequency-optimization results in Matteo Nerini and Bruno Clerckx, *Capacity of Two-User Wireless Systems Aided by Movable Signals* (`arXiv:2601.22358v2`), are formalized as stated, with standard modeling and domain conventions made explicit:

- **Closed-form Shannon AWGN capacity scope**: Following Sections 3–4 of the paper, single-user SIMO/MISO bounds, MAC/BC capacity regions, and sum-rate capacities are formalized directly in terms of the closed-form Shannon AWGN capacity formula $\log_2(1 + P N / \sigma^2)$ together with the algebraic channel-decoupling identities for uplink matched filtering and downlink matched beamforming.
- **Multi-antenna (`N >= 2`) and physical parameter domains**: Standard physical positivity hypotheses ($c > 0$, $d_A > 0$, $f > 0$, $\sigma^2 > 0$, $N \ge 1$) are stated explicitly where needed; in particular, the existence of infinitely many orthogonalizing frequencies (`exists_infinite_orthogonalizingFreq`) and the local-minimum characterization of the squared Dirichlet kernel (`dirichletModulus_no_nonzero_local_min`) explicitly require a multi-antenna array ($N \ge 2$).

## Source & Attribution

- **Title**: *Capacity of Two-User Wireless Systems Aided by Movable Signals*
- **Author(s)**: Matteo Nerini, Bruno Clerckx
- **Copyright**: Copyright © 2026 Matteo Nerini, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22358 (`arXiv:2601.22358v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all analytical system models, channel-orthogonalization theorems, capacity region characterizations, matched-filtering / matched-beamforming achievability identities, sum-rate capacity formulas, and constrained frequency optimization results in Sections 2–5 of `arXiv:2601.22358v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **System & Channel Model (`SystemModel.lean`, Section 2)**: Far-field line-of-sight (LoS) uniform linear array (ULA) antenna coordinates $x_n = (n - (N+1)/2) d_A$, user-antenna distances $d_{n,k} = d_k - x_n \sin(\theta_k)$, wavelength $\lambda = c / f$, uplink channel vectors $\mathbf{h}_{ul,k}$, downlink channels $\mathbf{h}_{dl,k} = \mathbf{h}_{ul,k}^T$ by reciprocity, stacked channel matrices $\mathbf{H}_{ul}, \mathbf{H}_{dl}$, linear AWGN input-output equations, norm identities $\mathbf{h}_{ul,k}^H \mathbf{h}_{ul,k} = \mathbf{h}_{dl,k} \mathbf{h}_{dl,k}^H = N \mathbf{I}_1$, and the exponential-sum factorization of $\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}$.
- **Channel Orthogonalization (`ChannelOrthogonalization.lean`, Section 3.1 & Section 5)**: Finite geometric-series reduction to the Dirichlet-type modulus $\lvert\sin(Nf\beta)/\sin(f\beta)\rvert$, necessary and sufficient characterization of orthogonalizing frequencies $f^\star = L f_A / (N \lvert\sin \theta_1 - \sin \theta_2\rvert)$ with $N \nmid L$ and $\theta_1 \neq \theta_2$, existence of infinitely many positive orthogonalizing frequencies for $N \ge 2$, and full coherent alignment $\lvert\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}\rvert = N$ at integer multiples of $f_A / \lvert\sin \theta_1 - \sin \theta_2\rvert$.
- **MAC & BC Capacity Regions (`CapacityRegions.lean`, Sections 3 & 4)**: Sylvester's determinant theorem for single-user SIMO and two-user cooperative MIMO MAC upper bounds, global maximization of the cooperative MIMO bound at orthogonal channels, MAC capacity region and interference-free matched filtering $\mathbf{z} = \mathbf{H}_{ul}^H \mathbf{y}_{ul}$ achieving sum-rate capacity $C_{ul} = \log_2(1 + P_1 N/\sigma^2) + \log_2(1 + P_2 N/\sigma^2)$, BC power-split capacity region and interference-free matched beamforming $\mathbf{x}_{dl} = N^{-1/2}\mathbf{H}_{dl}^H \mathbf{s}$, and symmetric-noise BC sum-rate capacity optimization $C_{dl} = 2\log_2(1 + P N/(2\sigma^2))$ uniquely attained at $P_1 = P_2 = P/2$.
- **Constrained Frequency Optimization (`FrequencyOptimization.lean`, Section 5)**: Calculus proof that the squared Dirichlet kernel $\sin^2(Nx)/\sin^2(x)$ has strictly negative second derivative $-2(N^2-1)h_N(x)$ at every nonzero critical point (so every local minimum is a global zero), global minimization over $[f_{\min}, f_{\max}]$ via either an in-band orthogonalizing frequency $f^\star$ or the optimal boundary endpoint $\{f_{\min}, f_{\max}\}$, and a concrete non-degenerate two-user instantiation.

*Scope boundary*: The Monte Carlo numerical average sum-rate curves and percentage comparisons over random angles in Section 5 (`Fig. 4`, comparing upper bound, constrained movable signals, and fixed signals under regularized zero-forcing) are empirical simulation plots rather than formal analytical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2601_22358.lean`: Top-level umbrella importing all four modules below.
- `Papers/arxiv_2601_22358/SystemModel.lean`: ULA geometry, LoS channels, reciprocity, and input-output models (`antennaCoord`, `userAntennaDistance`, `uplinkChannel`, `downlinkChannel`, `uplinkChannel_conjTranspose_mul_self`, `uplinkChannel_inner_factorization`).
- `Papers/arxiv_2601_22358/ChannelOrthogonalization.lean`: Dirichlet modulus, geometric-series formula, and orthogonalizing frequencies (`dirichletModulus`, `dirichletModulus_eq_abs_sin_div`, `isOrthogonalizingFreq`, `uplinkChannel_orthogonal_iff_isOrthogonalizingFreq`, `exists_infinite_orthogonalizingFreq`).
- `Papers/arxiv_2601_22358/CapacityRegions.lean`: MAC and BC capacity regions, matched filtering/beamforming, and sum-rate capacities (`macCapacityRegion`, `mimoCoopSumBound_le_orthogonal`, `matchedFilter_interference_free`, `bcCapacityRegion`, `matchedBeamforming_interference_free`, `bcSumRateCapacity`, `bcSumRate_le_capacity`).
- `Papers/arxiv_2601_22358/FrequencyOptimization.lean`: Constrained frequency optimization over $[f_{\min}, f_{\max}]$ and end-to-end instantiation (`dirichletModulus_no_nonzero_local_min`, `dirichletModulus_min_on_Icc_of_no_zero`, `optimalConstrainedFreq`, `optimalConstrainedFreq_isMinOn`, `concrete_two_user_system_witness`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_22358
lake exe axioms --module Papers.arxiv_2601_22358
```
