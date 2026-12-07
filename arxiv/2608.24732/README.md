# Certified Fidelity Susceptibility from Classical Shadows (`arXiv:2608.24732`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Kiran Adhikari, *Certified Fidelity Susceptibility from Classical Shadows* (`arXiv:2608.24732`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Certified Fidelity Susceptibility from Classical Shadows*
- **Author(s)**: Kiran Adhikari
- **Copyright**: Copyright © 2026 Kiran Adhikari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24732 (`arXiv:2608.24732v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops a Krylov-subspace and classical-shadow framework for computing and certifying the ground-state fidelity susceptibility $\chi_F(\lambda)$ of a finite-dimensional quantum Hamiltonian $H(\lambda)$ with non-degenerate ground state $|\Psi_0\rangle$ and perturbation $H_I = \partial_\lambda H$:

1. **Resolvent & Moment Reformulation (Section 2, Appendix A)**: Expresses $\chi_F = \langle \phi | (K^+)^2 | \phi \rangle = M_{-2}$ via the shifted Hamiltonian $K = H - E_0 I$, its Moore–Penrose pseudoinverse $K^+$, the connected perturbation $B = H_I - \langle H_I \rangle I$, and positive ground-state response moments $M_k = \operatorname{Re}\operatorname{Tr}(\rho_0 B K^k B)$.
2. **Krylov Lower-Bound Hierarchy & Moment Formula (Section 3, Theorems 1–2)**: Proves $0 \le \chi_F^{(1)} \le \chi_F^{(2)} \le \cdots \le \chi_F$ with $\chi_F - \chi_F^{(n)} = \|(I - P_n)|y\rangle\|^2$, exact shifted Hankel representation $\chi_F^{(n)} = m_n^\top \Gamma_n^{-1} m_n$ where $(\Gamma_n)_{ij} = M_{i+j+2}$, explicit order-1 and order-2 formulas, and finite termination at the number of distinct active excitation energies.
3. **Residual Minimization & Geometric Convergence (Section 3.1, Theorem 3, Corollary 4; Appendix B, Lemma 6, Theorem 7, Corollary 8)**: Proves the weighted polynomial residual representation $\chi_F - \chi_F^{(n)} = \min_{q \in \mathcal{Q}_{n+1}} \int_{\Delta_\phi}^{\Lambda_\phi} x^{-2} q(x)^2\, d\mu(x)$, the hyperbolic and geometric Chebyshev bounds $(\chi_F - \chi_F^{(n)})/\chi_F \le (1 + n\sqrt{\kappa_\phi})^2 / \cosh^2(n\theta_\phi) \le 4(1 + n\sqrt{\kappa_\phi})^2 \rho_\phi^{2n}$, and the explicit Krylov depth and moment budget $n_\varepsilon = \lceil (\sqrt{\kappa_\phi}/2)\ln(16\kappa_\phi^2 / (e^2 \varepsilon)) \rceil$, $k_{\max} = 2n$.
4. **Classical Shadows & Certified Lower Bound (Section 4, Appendix C, Theorem 5, Algorithm 1)**: Proves scale normalization $\widetilde{O}_k = B \widetilde{K}^k B$ with $\|\widetilde{O}_k\|_\infty \le \|B\|_\infty^2$, Weyl eigenvalue admissibility, the deterministic certified lower bound $\mathcal{B}(n) \le \chi_F$, Algorithm 1 ($\mathcal{B}^\star = \max_{n \in \mathcal{A}} \mathcal{B}(n) \le \chi_F$), trace-distance stability under imperfect ground-state preparation ($\eta_{\mathrm{tot}} = \eta + 2\varepsilon_p \|B\|_\infty^2$), $N$-qubit local Pauli classical-shadow unbiasedness, exact Pauli shadow norm $3^w$, local-observable shadow norm bound $4^w \|O\|_\infty^2$, median-of-means concentration, and the full probabilistic Theorem 5 guarantee with probability at least $1 - \delta$.
5. **Applications (Section 5)**: Formalizes the certified pure-state Quantum Fisher Information lower bound $F_\lambda = 4\chi_F \ge 4\mathcal{B}^\star$ and the linear static susceptibility extension $\chi_O = \left.\partial_h \langle O \rangle_h\right|_{h=0} = 2\langle \phi_O | K^+ | \phi_O \rangle$ with its shifted Hankel matrix $(\Gamma_n^{(O)})_{ij} = M_{i+j+1}^{(O)}$, monotone Krylov hierarchy, and prefactor-free geometric convergence $(\chi_O - \chi_O^{(n)})/\chi_O \le 1/\cosh^2(n\theta_{\phi_O}) \le 4\rho_{\phi_O}^{2n}$.

## Paper-to-Lean Map

All declarations live in `namespace Papers.arxiv_2608_24732`.

| Paper item (`main.tex`) | Lean declaration | Module |
| --- | --- | --- |
| Eqs. (1)–(4), Appendix A.1 (`sec:spectral_representation`) | `differentiated_groundState_eq`, `inner_excited_deriv_groundState`, `norm_sq_excitedProj_deriv_eq_fidelitySusceptibility`, `neg_second_deriv_log_fidelity_eq_fidelitySusceptibility` | `SpectralReduction` |
| Eqs. (5)–(9), Appendix A.2 (resolvent, $K^+$, $M_k$, $\mu$, $\kappa_\phi$) | `shiftedPinv_isMoorePenroseInverse`, `toEuclideanLin_shiftedPinv_eq_moorePenroseInverse`, `fidelitySusceptibility_eq_inner_B_shiftedPinv_sq_B`, `responseMoment_eq_trace`, `responseMomentInt_neg_two_eq_fidelitySusceptibility`, `responseCondNum_bounds` | `Defs` |
| Theorem 1 (`thm:krylov-lower-bound`, Eqs. (13)–(16)) | `isLeast_norm_sub_sq_krylovSubspace`, `chiF_sub_chiFApprox_eq_norm_sq`, `chiFApprox_succ_sub_eq_norm_sq`, `chiFApprox_monotone_hierarchy` | `Krylov` |
| Theorem 2 (`thm:moment-krylov`, Eqs. (19)–(20)), low-order & termination | `chiFApprox_eq_moment_quadForm`, `chiFApprox_one_eq`, `chiFApprox_two_eq`, `chiFApprox_eq_chiF_of_card_activeEnergies`, `chiFApprox_one_eq_chiF_of_condNum_eq_one` | `Krylov` |
| Lemma 6 (`lem:residual`, Eqs. (B4)–(B5)) | `isLeast_residual_integral`, `chiF_sub_chiFApprox_eq_sInf_residual_integral` | `Convergence` |
| Theorem 3 (`thm:geometric-convergence-main`, Eq. (17)) / Theorem 7 (`thm:geometric-convergence`, Eq. (B11)) | `geometric_convergence_cosh`, `geometric_convergence` | `Convergence` |
| Corollary 4 (`cor:krylov-depth-main`, Eq. (18)) / Corollary 8 (`cor:moment-budget`, Eqs. (B23)–(B24)) | `relative_error_le_of_krylovDepthBudget`, `krylovDepthBudget_le_linear_log`, `hankelMatrix_max_moment_index` | `Convergence` |
| Section 4 normalization & Weyl admissibility (Eqs. (21)–(22), (C6)) | `normalizedMoment_eq_trace`, `norm_normalizedObservable_le`, `normalized_moment_quadForm_eq`, `weyl_minEigenvalue_pos` | `CertifiedBound` |
| Theorem 5 (`thm:certified-shadow-bound`, deterministic, Eqs. (25)–(31)) | `certified_shadow_bound_deterministic` | `CertifiedBound` |
| Algorithm 1 (`alg:shadow-fidelity`, Eq. (32)) | `admissibleOrders`, `bestCertifiedBound`, `bestCertifiedBound_le_chiF` | `CertifiedBound` |
| Section 4.3 imperfect state preparation (Eqs. (34)–(35)) | `norm_trace_sub_mul_le_traceDistance`, `imperfect_groundState_moment_bias`, `certified_shadow_bound_imperfect_state` | `CertifiedBound` |
| Section 4.1 & Appendix C local Pauli classical shadows & median-of-means | `localPauliSnapshot_unbiased`, `localPauliEstimator_unbiased`, `localPauliSecondMoment_pauliTensor`, `localPauliSecondMoment_local_observable`, `medianOfMeans_simultaneous_prob_ge` | `ClassicalShadows` |
| Theorem 5 (`thm:certified-shadow-bound`, full probabilistic shadow form) | `certified_shadow_bound_prob` | `ClassicalShadows` |
| Section 5.1 Quantum Fisher Information (Eq. (36)) | `pureStateQFI`, `pureStateQFI_eq_four_mul_chiF`, `certified_qfi_lower_bound`, `bestCertified_qfi_lower_bound` | `Applications` |
| Section 5.2 Linear Static Susceptibility (Eqs. (37)–(41)) | `deriv_expect_eq_staticSusceptibility`, `staticSusceptibility_eq_two_mul_inner_shiftedPinv`, `staticChiApprox_monotone_hierarchy`, `staticChiApprox_eq_moment_quadForm`, `static_geometric_convergence_cosh`, `static_geometric_convergence` | `Applications` |
| Intended-domain non-vacuity witnesses | `witness_three_level_system`, `witness_rotating_spin_curve`, `witness_two_qubit_shadows` | `Applications` |

## Upstream Reuse

The formalization directly builds on canonical carriers and theorems from:

- **Mathlib**: Hermitian spectral theorem (`Matrix.IsHermitian.eigenvectorBasis`, `eigenvalues`), `EuclideanSpace`, `Matrix.toEuclideanCLM`, `Matrix.Norms.L2Operator`, `Submodule.starProjection`, `MeasureTheory.Measure.dirac`, `Polynomial.Chebyshev.T`, and `Real.artanh`.
- **TauCeti**: `LinearMap.moorePenroseInverse` (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`), entrywise operator norm `Matrix.norm_toEuclideanLin_le_of_entry_le_square` (`TauCeti.Analysis.Matrix.EntrywiseOpNorm`), and Frobenius-to-spectral bound `Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq` (`TauCeti.Analysis.Matrix.L2OpNorm`).
- **CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.traceDistance`, `Matrix.traceNorm`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.median`, and `Cslib.abs_median_sub_le`.

## Formalization Notes

- Every mathematical definition, lemma, theorem, corollary, and algorithm soundness guarantee in the source paper (`main.tex`) is formalized faithfully in `Papers/arxiv_2608_24732/`.
- Appendix A.2 and Figure 1 (`fig:tfim_algebra`) illustrate the proven Krylov convergence numerically on a finite transverse-field Ising chain; no standalone theorem depends on the figure data.
- In Theorem 3 / Theorem 7 (`geometric_convergence_cosh`, `geometric_convergence`) and the static-susceptibility convergence bounds (`static_geometric_convergence_cosh`, `static_geometric_convergence`), the proofs hold for all `n : ℕ` (strictly generalizing the paper's `n ≥ 1` hypothesis).
