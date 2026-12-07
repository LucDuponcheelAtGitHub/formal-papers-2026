# Variational Approach for Uniform Quantum Permutation Generators (`arXiv:2606.10230`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Farzam Nosrati, Nicolás Borrajo, Antonio Fernández Anta, and Vincenzo Mancuso, *"Variational Approach for Uniform Quantum Permutation Generators"* (`arXiv:2606.10230`).

Every compiled definition, structural lemma, empirical observation, and conjecture in `main.tex` is formalized in `namespace Papers.arxiv_2606_10230` on canonical `Mathlib` and `CslibFrontier` carriers (unitary group `Matrix.unitaryGroup`, `EuclideanSpace ℂ`, `Cslib.Quantum` kets, pure states, `IsDensityMatrix`, `partialTraceRight`, `traceDistance`, `pauliY`, `SimpleGraph`, `Equiv.Perm`, and `MonoidAlgebra ℝ`). Beyond the paper's statements, **both Conjecture 1 (exact uniformity of the recursive linear-topology swap matrix `M_n` for all `n ≥ 1`) and Conjecture 2 (intrinsic non-uniformity of the quantum Beneš circuit for `n = 8`, generalized to every `n = 2^k ≥ 8`) are proved unconditionally**, while Conjecture 3 is stated faithfully as the open proposition `ControlledSwapLowerBoundConjecture`.

## Source & Attribution

- **Title**: *Variational Approach for Uniform Quantum Permutation Generators*
- **Author(s)**: Farzam Nosrati, Nicolás Borrajo, Antonio Fernández Anta, Vincenzo Mancuso
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.10230 (`arXiv:2606.10230v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
|---|---|
| `Papers.arxiv_2606_10230` | Top-level umbrella re-exporting all seven submodules |
| `Papers.arxiv_2606_10230.Defs` | Permutation representation `permMatrix`, Definition 1 (`GeneratesUniformPermSuperposition`), `uniformPermChannel`, qubit register encoding `minQubitCount`, Pauli-`Y` rotation `rotationY`, Definition 2 (`setProduct`), `PCSCircuit`, `pcsPermProb`, and `gateListAlg` |
| `Papers.arxiv_2606_10230.QuantumChannel` | Coherent PCS unitary `pcsCircuitUnitary`, reduced channel `pcsChannel`, trace-distance cost `channelCost`, symmetric projector `symProjector`, Frobenius projection loss `projLoss`, and `regularRepMatrix` |
| `Papers.arxiv_2606_10230.LinearTopology` | Nearest-neighbor graph `pathGraph`, alternating layers `oddAdjLayer` / `evenAdjLayer`, Lemma 1 (`lemma_permutationI`), palindromic swap decomposition, `odd_three_needs_trailing_layer`, and `Ω(n²)`-size / `Ω(n)`-depth path-graph lower bounds |
| `Papers.arxiv_2606_10230.LinearAlgebraic` | Adjacent-swap algebra `adjSwapAlg`, Yang–Baxter braid relations, reduced-word wire-label products `wireProd`, upward-sweep commutation, and Fisher–Yates coset induction |
| `Papers.arxiv_2606_10230.LinearUniformity` | Recursive matrix `swapRecipMatrix` (`M_n`), closed-form wire-distance identity `swapRecipMatrix_eq_min`, and unconditional proofs of Observation 1 and Conjecture 1 for every `n ≥ 1` |
| `Papers.arxiv_2606_10230.BenesDefs` | Unbiased-switch impossibility (`n ≥ 3`), recursive half-split quantum Beneš circuit `benesCircuit`, explicit uniform `n = 4` angles `benes4Angles`, and rearrangeability `benesCircuit_rearrangeable` for all `n = 2^k` |
| `Papers.arxiv_2606_10230.BenesCircuit` | General half-split Beneš non-uniformity (`halfSplit_not_uniform`), unconditional proof of Conjecture 2 for `n = 8` and every `n = 2^k ≥ 8`, positive loss/cost corollaries, and open Conjecture 3 (`ControlledSwapLowerBoundConjecture`) |

## Statement Correspondence

| Source Label | Source Location | Lean Declaration | Module | Status |
|---|---|---|---|---|
| Permutation representation $U_\pi$ | `main.tex:112–118` | `permMatrix`, `permUnitaryHom`, `permMatrix_mulVec_tensorProductState` | `Defs` | Proved |
| Definition 1 (Uniform permutation superposition) | `main.tex:120–130` | `GeneratesUniformPermSuperposition`, `generatesUniformPermSuperposition_iff` | `Defs` | Formalized |
| Uniform permutation CPTP map $\mathcal{M}(\hat{\rho})$ | `main.tex:134–138` | `uniformPermChannel`, `isDensityMatrix_uniformPermChannel`, `partialTraceRight_uniformPermSuperposition` | `Defs` | Proved |
| Qubit register encoding ($\lceil\log_2 d\rceil$ qubits) | `main.tex:146–152` | `minQubitCount`, `le_two_pow_minQubitCount`, `two_pow_lt_of_lt_minQubitCount`, `registerSwapPerm_eq_coordSwaps` | `Defs` | Proved |
| Pauli-$Y$ rotation $\hat{R}_y(\theta) = e^{-i\theta\hat{Y}/2}$ | `main.tex:167–173` | `rotationY`, `exp_neg_I_mul_pauliY_eq_rotationY`, `rotationY_mulVec_ket_false`, `measureProb_rotationY_false`, `measureProb_rotationY_true` | `Defs` | Proved |
| Definition 2 (Set product $A \cdot B$) | `main.tex:191–197` | `setProduct`, `setProduct_eq_mul`, `setProduct_assoc`, `setProdPow` | `Defs` | Formalized & proved |
| Layered PCS circuit, reachability, and channel $\mathcal{E}_\Theta$ | `main.tex:175–205` | `PCSCircuit`, `pcsCircuitUnitary`, `pcsChannel`, `pcsChannel_eq_sum_permMatrix`, `generatesUniformPermSuperposition_of_uniform` | `Defs`, `QuantumChannel` | Proved |
| Trace-distance cost $\mathcal{L}(\Theta)$ and Frobenius loss $\mathcal{L}_{\mathrm{proj}}(\Theta)$ | `main.tex:206–225` | `channelCost`, `channelCost_eq_zero_iff`, `channelCost_pos_of_not_uniform`, `projLoss`, `projLoss_eq_zero_iff`, `projLoss_regularRep_eq_zero_iff` | `QuantumChannel` | Proved |
| Lemma 1 (Depth-$n$ linear-topology generation of $S_n$) | `main.tex:250–262, 386–418` | `lemma_permutationI`, `lemma_permutationI_even`, `lemma_permutationI_odd`, `swap_eq_palindromic_adjSwaps`, `linear_size_ge_choose_two`, `linear_depth_ge_sub_one` | `LinearTopology` | Proved |
| Recursive swap matrix $M_n$ and compact linear circuit | `main.tex:244, 276–290` | `swapRecipMatrix`, `swapRecipMatrix_eq_min`, `swapRecipMatrix_bounds`, `linearCircuit`, `compactLinearCircuit`, `linearCircuit_size`, `linearCircuit_depth`, `compactLinearCircuit_two_depth`, `compactLinearCircuit_depth` | `LinearUniformity` | Proved |
| Observation 1 (Empirical exactness for $n \le 12$) | `main.tex:294–296` | `linearCircuit_channelCost_eq_zero`, `linearCircuit_projLoss_eq_zero` | `LinearUniformity` | Proved for all $n \ge 1$ |
| Conjecture 1 (Uniformity & resources of linear circuit from $M_n$) | `main.tex:300–302` | `linear_swapMatrix_uniform`, `linearCircuit_angles_uniform`, `linearCircuit_generatesUniformPermSuperposition`, `conjecture1_linear_uniform_generator`, `witness_linear4_nondegenerate` | `LinearUniformity` | Proved unconditionally for all $n \ge 1$ |
| Unbiased binary switches impossibility ($n \ge 3$) | `main.tex:312–317` | `unbiased_switches_not_uniform`, `pcs_unbiased_not_uniform` | `BenesDefs` | Proved |
| Quantum Beneš circuit resources & rearrangeability ($n = 2^k$) | `main.tex:309, 330–336` | `benesCircuit`, `benesCircuit_depth`, `benesCircuit_size`, `benesCircuit_hasDisjointLayers`, `benes4_and_benes8_resources`, `benesCircuit_rearrangeable` | `BenesDefs` | Proved |
| Exact uniform $n = 4$ Beneš parameters | `main.tex:338–349` | `benes4Probs`, `benes4Angles`, `benes4_uniform`, `benes4_generatesUniformPermSuperposition`, `benes4_channelCost_eq_zero`, `benes4_projLoss_eq_zero`, `witness_benes4_nondegenerate` | `BenesDefs`, `BenesCircuit` | Proved |
| Conjecture 2 (Non-uniformity of quantum Beneš circuit for $n = 8$) | `main.tex:360–362` | `halfSplit_not_uniform`, `benesPow2_not_uniform`, `conjecture2_benes8_not_uniform`, `benes8_projLoss_regularRep_pos`, `benes8_channelCost_pos` | `BenesCircuit` | Proved unconditionally for $n = 8$ and all $n = 2^k \ge 8$ |
| Conjecture 3 (Asymptotic $\Omega(n^2)$-size / $\Omega(n)$-depth lower bound) | `main.tex:366–368` | `ControlledSwapLowerBoundConjecture`, `controlledSwapLowerBoundConjecture_iff` | `BenesCircuit` | Open conjecture (`Prop`) |

## Formalization Notes

All references below cite `main.tex` (`arXiv:2606.10230`):

1. **Orthonormality of ancillary branch states in Definition 1 (`main.tex:120–138`)**: Deriving the reduced uniform permutation channel $\mathcal{M}(\hat{\rho}) = \frac{1}{n!}\sum_{\pi \in S_n} \hat{U}_\pi \hat{\rho} \hat{U}_\pi^\dagger$ from Eq. (`eq:def1`) by tracing out the ancilla requires the permutation-indexed ancilla states $\{\ket{\varphi_\pi}_a\}_{\pi \in S_n}$ to be orthonormal; Eq. (`eq: G quantum consensus`) at `main.tex:136` also writes $\hat{\rho}_0$ in place of the system state $\hat{\rho}$ on the right-hand side. In Lean, `GeneratesUniformPermSuperposition` includes `Orthonormal ℂ φ` explicitly, `partialTraceRight_uniformPermSuperposition` proves the exact partial-trace identity, and `orthonormal_fiberAncilla_of_uniform` proves that every uniform PCS circuit automatically produces orthonormal ancilla states.
2. **Swap probability trigonometric convention (`main.tex:171` vs. `main.tex:276`)**: `main.tex:171` specifies non-swap probability $\cos^2(\theta/2)$ (hence swap probability $\sin^2(\theta/2)$) from $\hat{R}_y(\theta)\ket{0} = \cos(\theta/2)\ket{0} + \sin(\theta/2)\ket{1}$, whereas `main.tex:276` writes $p_{ij} = \cos^2(\theta_{ij}/2) = 1 - 1/m_{ij}$. The two conventions are identical under $\theta \mapsto \pi - \theta$; our formalization uses the `main.tex:171` convention (`swapProbOfAngle θ = Real.sin (θ / 2) ^ 2`) consistently throughout, with `linearCircuitAngles` realizing exact swap probability $1 - 1/m_{ij}$ and non-swap probability $1/m_{ij}$.
3. **Inserted anti-diagonal length in the recursion for $M_n$ (`main.tex:281` vs. `main.tex:287–289`)**: Prose at `main.tex:281` refers to "two additional anti-diagonals of length $n$" inserted into the $(n-1) \times n$ matrix $M_n$; as confirmed by the explicit examples ($n = 3, 4$) and formulas at `main.tex:287–289`, each anti-diagonal has length $n - 1$. `swapRecipMatrix` implements the exact $(n-1) \times n$ matrix matching `main.tex:287–289`.
4. **Layer-2 pairs of the $n = 8$ Beneš circuit (`main.tex:358` vs. `main.tex:309, 330`)**: `main.tex:309, 330, 358` specify $n \log_2 n - n/2 = 20$ controlled-SWAP gates across $2\log_2 8 - 1 = 5$ disjoint layers ($4$ disjoint pairs per layer), whereas prose at `main.tex:358` lists six overlapping pairs `{(1,3),(2,4),(3,5),(4,6),(5,7),(6,8)}` for layer 2 instead of the four disjoint recursive half-split pairs `{(1,3),(2,4),(5,7),(6,8)}`. `benesCircuit 3` implements the standard 20-gate recursive half-split Beneš network (proved in `benes4_and_benes8_resources`, `benesCircuit_hasDisjointLayers`, and `benesCircuit_rearrangeable`), and `halfSplit_not_uniform` proves non-uniformity for *any* pair-preserving outer layers and arbitrary independent middle distributions on the top and bottom halves.
5. **Trailing $E_1$ factor for odd $n$ in Appendix A (`main.tex:417` vs. `main.tex:261, 399`)**: Lemma 1 (`main.tex:261, 399`) states that for odd $n$, every permutation lies in $(E_1 \cdot E_2)^{(n-1)/2} \cdot E_1$, whereas the closing summary sentence of Appendix A (`main.tex:417`) writes $(E_1 \cdot E_2)^k$ with $k = \lceil (n-1)/2 \rceil$ without the trailing $\cdot E_1$ factor. `odd_three_needs_trailing_layer` proves that for $n = 3$ ($k = 1$), the reversal permutation `revPerm 3` does not lie in $(E_1 \cdot E_2)^1$, confirming that the trailing $\cdot E_1$ factor in Lemma 1 (`main.tex:261`) is necessary.
