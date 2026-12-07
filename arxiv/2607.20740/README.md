# High-Resolution Decomposition of Canonical Hamiltonian Systems (`arXiv:2607.20740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaja Krhac and Frederic P. Schuller, *High-resolution decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`, `math-ph` / `math.MP`, July 2026).

## Scope

- **Scope**: Formalizes all mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries across Sections 1–4 of `arXiv:2607.20740v1`:
  1. Multi-index combinatorics, locations sets, and finite-set Möbius inclusion-exclusion (§1, §3.4, §4.1);
  2. Low-resolution canonical Hamiltonian and Dirac structures on $T^*Q$ (§2.1–§2.3: canonical equations of motion, rate of change, port space, and low-resolution Dirac structure $\mathscr{D}$);
  3. Soldered vector bundles over Cartesian products of manifolds and dimension identities (§3.4: soldered bundle sum $C \solder D$, projection, and dimension formula);
  4. Point-splitting and point-merging calculus on product manifolds and their tangent/cotangent bundles (§3.1–§3.3: $s^U$, $m^U$, $S^U_\times$, $M^U_\times$, $S^{U\times}$, $M^{U\times}$, and duality);
  5. High-resolution energy storage decomposition (§4.1–§4.2: $H_{i_1\dots i_r}$, $dH$ decomposition, factor curves $x_{i_1\dots i_r}$, velocity relations, and total port space);
  6. Pullback of Liouville and canonical symplectic forms under cotangent splitting, the high-resolution Dirac structure $\mathscr{D}_N$, equivalence with Hamilton's equations, and the Legendre-analogue transition maps $\mu_n, \sigma_{i_1\dots i_r}$ (§4.3);
  7. Topological interconnection refinement of $\mathscr{D}_N$ into open single-factor Dirac structures $\mathscr{D}_{\omega_n}$, higher-rank junction Dirac structures $\mathscr{D}_{i_1\dots i_r}$, and the interconnection Dirac structure $\mathscr{D}_{\mathrm{int}}$ (§4.4), together with a non-vacuity instantiation on a coupled $N = 2$ canonical harmonic oscillator.
- **Formalization note disclosure**: In the definition of $\mathscr{D}_{\mathrm{int}}$ in §4.4 (Topological refinement of the Dirac structure), the compiled preprint sums over $i \in \mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)$ instead of $i \in \bigcup_{r=2}^N \mathcal{I}(r)$ in the equation for $-v_n$. `ErratumCounterexamples.lean` formalizes the literal statement (`unamendedInterconnectionDiracFiber`), proving counterexamples showing that it is neither isotropic (`unamendedInterconnectionDirac_not_isotropic`) nor equivalent to $\mathscr{D}_N$ (`unamendedInterconnectionDirac_not_eq_highResDirac`), and `InterconnectionRefinement.lean` formalizes the repaired interconnection structure (`interconnectionDiracFiber`), proving isotropy, half-rank, and exact equivalence with $\mathscr{D}_N$ (`mem_highResDiracFiber_iff_interconnected`). See `## Formalization Notes` for full details.

## Section-to-Module Mapping

| Source Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| §1–§2.1 (Multi-indices, locations sets, Möbius inversion) | `Papers/arxiv-2607.20740/MultiIndex.lean` | `MultiIndex`, `TotalMultiIndex`, `card_multiIndex`, `card_totalMultiIndex`, `locationsSet`, `solderUnion`, `mobiusComponent`, `sum_mobiusComponent_eq`, `mobiusComponent_eq_zero_of_eq`, `eq_mobiusComponent_of_sum_eq` |
| §2.2–§2.3 (Low-resolution canonical port-Hamiltonian & Dirac structure) | `Papers/arxiv-2607.20740/LowResPortHamiltonian.lean` | `canonicalLiouvilleForm`, `canonicalSymplecticForm`, `IsHamiltonianTrajectory`, `EnergyStorage`, `LowResPortFiber`, `lowResDiracFiber`, `mem_lowResDirac_iff_isHamiltonianTrajectory`, `lowResDiracEffortEquiv`, `lowResDirac_isotropic`, `deriv_energy_eq_zero_of_mem_lowResDirac` |
| §2.4 (Soldered bundles over product manifolds) | `Papers/arxiv-2607.20740/SolderedBundle.lean` | `SolderBundle`, `solderProj`, `solderFiberEquiv`, `solder_dim_identity`, `solderDisjointEquiv`, `solderWhitneyEquiv`, `solderAssocEquiv`, `TotalSolderedBundle`, `totalSolderedBundleEquiv` |
| §3 (Splitting and merging calculus on product manifolds & cotangent bundles) | `Papers/arxiv-2607.20740/SplitMerge.lean` | `pointSplit`, `pointMerge`, `mfderiv_pointSplit_comp_pointMerge_apply`, `sum_mfderiv_pointMerge_comp_pointSplitSingle`, `tangentSplitEquiv`, `cotangentSplitEquiv`, `cotangentBundleSplit`, `cotangentBundleMerge`, `cotangentBundleSplitEquiv`, `splitCotangentPullback_apply_eq`, `mergeCotangentPullback_apply_eq` |
| §4.1–§4.2 (High-resolution energy storage decomposition) | `Papers/arxiv-2607.20740/HighResEnergyStorage.lean` | `TotalConfig`, `SplitPhaseSpace`, `SubPhaseSpace`, `highResEnergyFunction`, `sum_highResEnergyFunction_eq`, `hamiltonianDiff_eq_sum_pullback`, `highResCurve`, `sum_highResEnergy_along_curve`, `subCurveVelocity_eq_merge`, `totalHighResPortFiberEquivSolder` |
| §4.3.1 (Symplectic pullback and sub-factor operators) | `Papers/arxiv-2607.20740/SymplecticSplit.lean` | `mpullback_cotangentBundleSplit_sum_liouvilleForm`, `mpullback_cotangentBundleSplit_sum_symplecticForm`, `canonicalSymplecticForm_merge_eq_sum`, `subFactorCovectorPullback`, `subFactorTangentPushforward`, `sum_subFactorTangentPushforward_singleton` |
| §4.3.2–§4.3.3 (High-resolution Dirac structure $\mathscr{D}_N$, trajectory equivalence, Legendre maps) | `Papers/arxiv-2607.20740/HighResDirac.lean` | `highResDiracFiber`, `highResDirac_isotropic`, `finrank_highResDiracFiber_mul_two`, `mem_highResDiracFiber_iff_mem_lowResDiracFiber`, `isHamiltonianTrajectory_iff_highResDirac`, `legendreMu`, `legendreSigma`, `legendreSigma_comp_legendreMu` |
| §4.4 (Topological interconnection refinement) | `Papers/arxiv-2607.20740/InterconnectionRefinement.lean` | `OpenPortFiber`, `deriv_energy_add_external_power_eq_zero`, `singleFactorOpenDiracFiber`, `higherRankJunctionDiracFiber`, `interconnectionDiracFiber`, `interconnectionDirac_isotropic`, `finrank_interconnectionDirac_mul_two`, `interconnectedDiracSet`, `mem_highResDiracFiber_iff_interconnected` |
| §4.4 (counterexamples for literal $\mathscr{D}_{\mathrm{int}}$ summation range) | `Papers/arxiv-2607.20740/ErratumCounterexamples.lean` | `unamendedInterconnectionDiracFiber`, `unamendedInterconnectionDirac_not_isotropic`, `unamendedInterconnectionDirac_not_eq_highResDirac` |
| §§4.1–4.4 (Coupled $N = 2$ harmonic oscillator instantiation) | `Papers/arxiv-2607.20740/CoupledOscillatorExample.lean` | `coupledOscillatorHamiltonian`, `coupledOscillator_rankTwo_energy`, `coupledOscillator_isHamiltonianTrajectory`, `coupledOscillator_mem_interconnectedDiracSet` |

## Formalization Notes

Source paper: Kaja Krhac and Frederic P. Schuller, *High-resolution decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`, `math-ph` / `math.MP`, July 2026).

### 1. Summation Range in the Interconnection Dirac Structure ($\mathscr{D}_{\mathrm{int}}$, §4.4)

#### Source Location
Section 4.4 ("Isolation of the pure interconnection Dirac structure"), definition of $\mathscr{D}_{\mathrm{int}}$ (`arXiv:2607.20740v1`).

#### Description of the Discrepancy
In the definition of $\mathscr{D}_{\mathrm{int}}$ in §4.4, the topological interconnection Dirac structure $\mathscr{D}_{\mathrm{int}} \subset P$ on the total port space $P = \bigoplus_{i \in \mathcal{I}} P_i$ (where $\mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)$) is printed as:
$$
\mathscr{D}_{\mathrm{int}} := \left\{ \bigoplus_{i \in \mathcal{I}}^{\mathrm{lex}} (v_{i_1\dots i_r}, z_{i_1\dots i_r}) \in P \;\middle|\;
\begin{array}{ll}
-v_n = \sum_{i \in \mathcal{I}} \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q}(\overline{\pi(v_n)}) \right]^* v_{i_1\dots i_r} & \forall n \in \{1,\dots,N\} \\
z_{i_1\dots i_r} = \sum_{n=1}^N \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q}(\overline{\pi(y_n)}) \right]_* z_n & \forall i \in \bigcup_{r=2}^N \mathcal{I}(r)
\end{array}
\right\}.
$$
In the first condition (for $-v_n$), the right-hand side sums over all multi-indices $i \in \mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)$ rather than over higher-rank multi-indices $i \in \bigcup_{r=2}^N \mathcal{I}(r)$. Because the rank-1 terms $(m) \in \mathcal{I}(1)$ satisfy $\left[ s^{T^*Q}_m \circ m_n^{T^*Q} \right]^* v_m = \delta_{mn} v_n$, including $r = 1$ in the sum adds $+v_n$ to the right-hand side, changing the relation from
$$
-v_n = \sum_{i \in \bigcup_{r=2}^N \mathcal{I}(r)} \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q}(\overline{\pi(v_n)}) \right]^* v_{i_1\dots i_r}
$$
to $-2v_n = \sum_{i \in \bigcup_{r=2}^N \mathcal{I}(r)} \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q}(\overline{\pi(v_n)}) \right]^* v_{i_1\dots i_r}$.

As a consequence, the unamended relation fails both stated properties in Section 4.4 of `arXiv:2607.20740v1`:
1. **Failure of isotropy (Dirac structure condition)**: Under the canonical symmetric bilinear pairing $\langle\!\langle (v^{(1)}, z^{(1)}), (v^{(2)}, z^{(2)}) \rangle\!\rangle = \sum_{i \in \mathcal{I}} \bigl(v^{(1)}_i(z^{(2)}_i) + v^{(2)}_i(z^{(1)}_i)\bigr)$, the unamended subspace is not isotropic: the rank-1 pairing terms contribute $\sum_{n=1}^N v_n(z_n)$ whereas the higher-rank pairing terms contribute $\sum_{n=1}^N (-2 v_n)(z_n) = -2 \sum_{n=1}^N v_n(z_n)$, leaving a nonzero residual $-\sum_{n=1}^N v_n(z_n)$.
2. **Failure of network equivalence (§4.4, interconnected Dirac network)**: Eliminating the auxiliary variables $(u_{i_1\dots i_r}, y_{i_1\dots i_r})$ between $\mathscr{D}_{\omega_n}$, $\mathscr{D}_{i_1\dots i_r}$, and the unamended $\mathscr{D}_{\mathrm{int}}$ yields $2 e_n = \sum_{i \in \bigcup_{r=2}^N \mathcal{I}(r)} \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q} \right]^* e_{i_1\dots i_r}$ instead of $e_n = \sum_{i \in \bigcup_{r=2}^N \mathcal{I}(r)} \left[ s^{T^*Q}_{i_1\dots i_r} \circ m_n^{T^*Q} \right]^* e_{i_1\dots i_r}$ (§4.3, $\mathscr{D}_N$), so the interconnected subbundle does not coincide with the high-resolution Dirac structure $\mathscr{D}_N$.

#### Formalized Counterexamples and Adjusted formulation
In `Papers/arxiv-2607.20740/ErratumCounterexamples.lean` and `Papers/arxiv-2607.20740/InterconnectionRefinement.lean` (for $N = 2$ on $T^*(\mathbb{R} \times \mathbb{R})$ at $z_0 = 0$):
- `unamendedInterconnectionDiracFiber` formalizes the literal $\mathscr{D}_{\mathrm{int}}$ definition from §4.4.
- `unamendedInterconnectionDirac_not_isotropic` constructs an explicit element $v$ in the unamended subspace with $\sum_{i \in \mathcal{I}} v_i(z_i) = \tfrac{1}{2} \neq 0$, disproving isotropy.
- `unamendedInterconnectionDirac_not_eq_highResDirac` constructs an explicit element $p \in \mathscr{D}_{2, z_0}$ that has no realization via the unamended interconnected network of §4.4.
- `interconnectionDiracFiber` restricts the first summation in $\mathscr{D}_{\mathrm{int}}$ to $i \in \bigcup_{r=2}^N \mathcal{I}(r)$; under this restriction, `interconnectionDirac_isotropic`, `finrank_interconnectionDirac_mul_two`, and `mem_highResDiracFiber_iff_interconnected` prove that $\mathscr{D}_{\mathrm{int}}$ is a Dirac structure (isotropic and half-dimensional) and that the interconnected network of §4.4 reproduces $\mathscr{D}_N$ identically.

## Source & Attribution

- **Title**: *High-resolution decomposition of canonical Hamiltonian systems*
- **Authors**: Kaja Krhac, Frederic P. Schuller
- **Source**: [https://arxiv.org/abs/2607.20740](https://arxiv.org/abs/2607.20740) (`arXiv:2607.20740v1`, submitted July 22, 2026; updated July 24, 2026)
- **Copyright**: Copyright © 2026 Kaja Krhac, Frederic P. Schuller (retained under license)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2607.20740.lean`, `Papers/arxiv-2607.20740/*.lean`, and `Papers/arxiv-2607.20740/README.md`) is an AI-generated formalization adapted from `arXiv:2607.20740v1`.
- **Non-Endorsement**: No endorsement by the original authors is implied.
