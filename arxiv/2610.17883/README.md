# Dynamics of low energy wave packets in the one-dimensional quantum Heisenberg ferromagnet (`arXiv:2610.17883v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dynamics of low energy wave packets in the one-dimensional quantum Heisenberg ferromagnet*
- **Author(s)**: Mateusz Kwaśnicki, Marcin Napiórkowski, Sören Petrat, Michał Pietruszka
- **Copyright**: Copyright © 2026 Mateusz Kwaśnicki, Marcin Napiórkowski, Sören Petrat, Michał Pietruszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17883 (`arXiv:2610.17883v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2610.17883v1` proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses.

Every definition, construction, intermediate identity, lemma, proposition, theorem, corollary, and remark in the compiled preprint is formalized inside `namespace Papers.arxiv_2610_17883` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Two minor hypothesis discrepancies found in `arXiv:2610.17883v1` are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `Papers/arxiv_2610_17883.lean` | Umbrella | Publicly re-exports all 13 modules below. |
| `Papers/arxiv_2610_17883/Defs.lean` | Sections 1.1–1.2 | Periodic spin-$S$ lattice Hilbert space `SpinChainSpace`, tensor equivalence `spinChainTensorEquiv`, site spin operators, Heisenberg Hamiltonian `heisenbergHam` and `heisenbergHamPM`, vacuum state, magnon dispersion, spin-wave creation operators, two-magnon basis states, free pair energy, and wave-packet definitions and assumptions. |
| `Papers/arxiv_2610_17883/SpinAlgebra.lean` | Section 1.2 | Raising/lowering action on single-site basis kets, all six spin commutation relations (Eq. (3)), nilpotency $(S_x^+)^2 = 0$ for $S = 1/2$, and commutativity at distinct sites. |
| `Papers/arxiv_2610_17883/Basic.lean` | Section 1.2 | Action of site spin operators on configurations and vacuum, $H_\Lambda \Omega = 0$, $[H_\Lambda, S^+] = 0$, ferromagnetic ground-state degeneracy $H_\Lambda (S^+)^n \Omega = 0$, and two-site overlap identities. |
| `Papers/arxiv_2610_17883/OneSpinWave.lean` | Section 1.2 | One-spin-wave eigenvalue equation $H_\Lambda S^+(\mathbf{k}) \Omega = S \epsilon(\mathbf{k}) S^+(\mathbf{k}) \Omega$ for $L \ne 2$ (`heisenbergHam_spinWaveOp_vacuum`), plus the $L = 2$ counterexample (`oneSpinWave_L2_counterexample`). |
| `Papers/arxiv_2610_17883/TwoSpinWave.lean` | Section 1.2 | Two-spin-wave expected energy error bound (`twoSpinWave_expected_energy_bound`, Eq. (9)). |
| `Papers/arxiv_2610_17883/SingularOperators.lean` | Appendix A | Periodic discrete Hilbert transform `periodicHilbertTransform`, Plancherel bound (Lemma A.1, `norm_periodicHilbertTransform_le`), singular operators `singularOpT` and `singularOpTPrime`, and uniform $\ell^2$ boundedness (Theorem 3, `uniform_boundedness_singularOp`). |
| `Papers/arxiv_2610_17883/SpectralAnalysis.lean` | Section 3 | Definition 3.1 (`deltaParam`, `hDeltaMat`, `hDeltaOp`), sharp positivity repair (`deltaParam_pos_of_two_mul_abs_lt`) and counterexamples (`def3_1_erratum_counterexample`), $\delta = 0$ remark, exact spectral decomposition (Theorem 2, `thm_spectral_decomposition`), eigenvector $\ell^\infty$ bounds (Proposition 3.2, `prop_3_8_a_regular`, `prop_3_8_a_uniform`), boundary bound (Proposition 3.3, `prop_3_8_b`), and eigenvalue comparison (Proposition 3.4, `prop_hdelta_eigenvalues_comparison`). |
| `Papers/arxiv_2610_17883/TwoBodyReduction.lean` | Section 2 | Two-excitation wave-function space `TwoBodyWaveSpace`, embedding `twoExcState`, norm identity $\|\Psi\|^2 = 2 \|\psi\|^2$, discrete graph Laplacians, two-body Hamiltonian `twoBodyHamOp`, and reduction of the Schrödinger dynamics (`heisenbergHam_twoExcState`, `wave_exp_twoExcState`). |
| `Papers/arxiv_2610_17883/OneBodySpace.lean` | Section 2 | Definition 2.1 (`OneBodySpace`), Remark 2.2 (extension converse, dimension formula, cosine basis `cosModeVec` and spanning), and one-body effective Hamiltonian `oneBodyHamOp` / `oneBodyHamSubOp`. |
| `Papers/arxiv_2610_17883/OneBodyReduction.lean` | Section 2 | Relative-motion ansatz `ansatzWaveFn` and `oneBodyAnsatzMap`, norm identity, Proposition 2.3 (`heisenbergHam_oneBodyAnsatzMap`), Corollary 2.4 (`wave_exp_oneBodyAnsatzMap`), and wave-packet normalization (`norm_sq_wavePacketInit`). |
| `Papers/arxiv_2610_17883/EigenvalueComparison.lean` | Section 3 | Corollary 3.5 (`cor_lambdakj`), Neumann comparison via Weyl's inequality, and Proposition 3.6 (`prop_eigenvalue_comparison_spin`). |
| `Papers/arxiv_2610_17883/MainTheorem.lean` | Sections 1.2 & 4 | Exact eigenvector-cosine overlap (`inner_spinOneBodyEigVec_cosModeVec_mul_sub`), exact evolution error decomposition (`norm_sq_wavePacket_diff_eq`), Remark 1.1(a) (`remark_1_1_a`), Main Theorem (Theorem 1, `thm_wave_packet`), and Remark 1.1(b) (`remark_1_1_b`). |
| `Papers/arxiv_2610_17883/ShortTimeHeuristics.lean` | Sections 1.3 & 4 | Remark 4.1 (`remark_4_1`), joint non-vacuity of `WavePacketAssumptions` (`wavePacketAssumptions_nonvacuous`), short-time Duhamel estimate (Proposition 4.2, `prop_short_times`), Section 1.3 heuristics (`heisenbergHam_optimality_est_pre`, `heisenbergHam_optimality_est`, `heisenbergHam_optimality_first_moment`), and exact $K = 0$ asymptotics (Remark 4.3, `exact_energy_diff_one_dim_K_zero`, `exact_delta_one_dim_K_zero`). |

## Main Results Index

All declarations live in `namespace Papers.arxiv_2610_17883`:

- **Theorem 1** (main wave-packet approximation bound): `thm_wave_packet` in `MainTheorem.lean`
- **Remark 1.1(a)–(b)**: `remark_1_1_a`, `remark_1_1_b` in `MainTheorem.lean`
- **Section 1.2 spin algebra, ground states, 1- and 2-spin-wave results**: `heisenbergHam_eq_heisenbergHamPM`, `heisenbergHam_pow_totalSpinPlus_vacuum`, `heisenbergHam_spinWaveOp_vacuum`, `twoSpinWave_expected_energy_bound`
- **Section 1.3 optimality heuristics**: `heisenbergHam_optimality_est_pre`, `heisenbergHam_optimality_est`, `heisenbergHam_optimality_first_moment` in `ShortTimeHeuristics.lean`
- **Definition 2.1 & Remark 2.2**: `OneBodySpace`, `remark_2_2_a_converse`, `finrank_oneBodySpace_eq`, `span_cosModeVec_eq_top` in `OneBodySpace.lean`
- **Proposition 2.3 & Corollary 2.4**: `heisenbergHam_oneBodyAnsatzMap`, `wave_exp_oneBodyAnsatzMap` in `OneBodyReduction.lean`
- **Definition 3.1**: `deltaParam`, `hDeltaMat`, `hDeltaOp`, `hDeltaCLM` in `SpectralAnalysis.lean`
- **Theorem 2**: `thm_spectral_decomposition` in `SpectralAnalysis.lean`
- **Propositions 3.2, 3.3, 3.4**: `prop_3_8_a_regular`, `prop_3_8_a_uniform`, `prop_3_8_b`, `prop_hdelta_eigenvalues_comparison`, `prop_hdelta_eigenvalues_comparison_div` in `SpectralAnalysis.lean`
- **Corollary 3.5 & Proposition 3.6**: `cor_lambdakj`, `prop_eigenvalue_comparison_spin` in `EigenvalueComparison.lean`
- **Remark 4.1, Proposition 4.2, Remark 4.3**: `remark_4_1`, `prop_short_times`, `exact_energy_diff_one_dim_K_zero`, `exact_delta_one_dim_K_zero` in `ShortTimeHeuristics.lean`
- **Theorem 3 & Lemma A.1**: `uniform_boundedness_singularOp`, `norm_periodicHilbertTransform_le` in `SingularOperators.lean`

## Formalization Notes

This section records minor hypothesis discrepancies verified against the compiled LaTeX source of *Dynamics of low energy wave packets in the one-dimensional quantum Heisenberg ferromagnet* (`arXiv:2610.17883v1`, `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`). Each entry is backed by a compiling Lean 4 counterexample under the paper's standing assumptions and a proved repair.

### 1. One-spin-wave eigenvalue equation at $L = 2$ (Section 1.2)

- **Location**: Section 1.2, line 231 of `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex` (`arXiv:2610.17883v1`).
- **Stated claim**: Under the unordered nearest-neighbor bond sum $H_\Lambda = \sum_{\langle \mathbf{x}, \mathbf{y} \rangle \subset \Lambda} (S^2 - \mathbf{S}_{\mathbf{x}} \cdot \mathbf{S}_{\mathbf{y}})$ with periodic boundary conditions on $\Lambda = \{1, \dots, L\}^d$, the one-spin-wave state $S^+(\mathbf{k})\Omega$ satisfies $H_\Lambda S^+(\mathbf{k}) \Omega = S \epsilon(\mathbf{k}) S^+(\mathbf{k}) \Omega$, where $\epsilon(\mathbf{k}) = 2 \sum_{j=1}^d (1 - \cos(2\pi k_j / L))$.
- **Discrepancy**: For $L = 2$, the periodic steps $+e_j$ and $-e_j$ coincide modulo $2$, so each site has $d$ unordered nearest-neighbor bonds rather than $2d$, and the eigenvalue is $\tfrac{1}{2} S \epsilon(\mathbf{k})$ rather than $S \epsilon(\mathbf{k})$.
- **Formal counterexample**: `Papers.arxiv_2610_17883.oneSpinWave_L2_counterexample` in `Papers/arxiv_2610_17883/OneSpinWave.lean` verifies that for $d = 1$, $L = 2$, $S = 1/2$, and $k = 1$, $H_\Lambda S^+(1) \Omega = S^+(1) \Omega \ne 2 S^+(1) \Omega = S \epsilon(1) S^+(1) \Omega$.
- **Repair**: Add the hypothesis $L \ne 2$ (which covers $L = 1$ and all $L \ge 3$). Proved as `Papers.arxiv_2610_17883.heisenbergHam_spinWaveOp_vacuum` in `Papers/arxiv_2610_17883/OneSpinWave.lean`.

### 2. Positivity hypothesis for $\delta = \cos(\pi K / L)$ in Definition 3.1 (Section 3)

- **Location**: Section 3, Definition 3.1 (lines 585–588 of `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, `arXiv:2610.17883v1`, defining $\delta$ and the relative one-body Hamiltonian $h_\delta$).
- **Stated claim**: Assuming $L \ge 4$ and $|K| < L$, the parameter $\delta = \cos(\pi K / L)$ lies in $(0, 1]$.
- **Discrepancy**: Whenever $L \le 2|K| < 2L$, one has $\pi / 2 \le \pi |K| / L < \pi$, so $\delta = \cos(\pi K / L) \le 0$.
- **Formal counterexamples**: `Papers.arxiv_2610_17883.deltaParam_four_two` ($L = 4, K = 2 \implies \delta = 0$), `Papers.arxiv_2610_17883.deltaParam_four_three_neg` ($L = 4, K = 3 \implies \delta = -\sqrt{2}/2 < 0$), and `Papers.arxiv_2610_17883.def3_1_erratum_counterexample` in `Papers/arxiv_2610_17883/SpectralAnalysis.lean`.
- **Repair**: Replace $|K| < L$ by the sharp condition $2|K| < L$, which guarantees $\delta \in (0, 1]$. Proved as `Papers.arxiv_2610_17883.deltaParam_pos_of_two_mul_abs_lt` in `Papers/arxiv_2610_17883/SpectralAnalysis.lean`.
