# Exact Certification of a Positive-Order Rényi Additivity Violation (`arXiv:2608.17376`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Artus Krohn-Grimberghe, *"Exact certification of a positive-order Rényi additivity violation for an explicit channel pair"* (`arXiv:2608.17376`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Exact certification of a positive-order Rényi additivity violation for an explicit channel pair*
- **Author(s)**: Artus Krohn-Grimberghe
- **Copyright**: Copyright © 2026 Artus Krohn-Grimberghe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17376 (`arXiv:2608.17376v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves unconditionally that for the explicit pair of $4 \to 3$ quantum channels $(\mathcal{N}_R, \mathcal{N}_{\bar{S}})$ constructed from the $6$-dimensional CHLMW subspaces $R, S \subset \mathbb{C}^4 \otimes \mathbb{C}^3$ over $\mathbb{Z}[\omega]$ ($\omega = e^{2\pi i/3}$), the minimum-output Rényi entropy strictly violates additivity at every positive order $p \in (0, 1/22]$:
$$
  S_p^{\min}(\mathcal{N}_R \otimes \mathcal{N}_{\bar{S}})
  < S_p^{\min}(\mathcal{N}_R) + S_p^{\min}(\mathcal{N}_{\bar{S}}).
$$

Every step of the paper's proof chain is kernel-verified in Lean 4:
1. **Choi representation, PPT witness lemmas, and Rényi entropy envelope**: exact Choi–channel identity (`lem:product`), partial-transpose product-expectation lower bound (`lem:decomp`), spectral lift to arbitrary density matrices, and the three-eigenvalue extreme-point lower bound (`lem:envelope`).
2. **Explicit $\mathbb{Z}[\omega]$ channel pair**: exact Eisenstein arithmetic (`ZOmega`), the 12 basis vectors of $R$ and $S$ from Appendix A, orthogonal projections $P_R, P_{\bar{S}}$, diagonal marginals $M_R = \mathrm{diag}(5/3, 3/2, 3/2, 4/3)$ and $M_{\bar{S}} = \mathrm{diag}(4/3, 3/2, 3/2, 5/3)$, CPTP verification for $\mathcal{N}_R, \mathcal{N}_{\bar{S}}, \mathcal{N}_R \otimes \mathcal{N}_{\bar{S}}$, and the exact local real-orthogonal symmetry relating $J_{\bar{S}}$ to $J_R$.
3. **Certified uniform output floor and cap (`prop:floorcap`)**: exact congruent $\mathbb{Z}[\omega]$ PPT witnesses and Cholesky + sparse Cauchy–Schwarz diagonal-dominance PSD certificates proving all four decompositions for $J_R$ (and by local orthogonal symmetry all four for $J_{\bar{S}}$), establishing $\mathrm{spec}(\mathcal{N}_T(\rho)) \subset [301/100000, 2/3]$ for all density matrices $\rho$ on $\mathbb{C}^4$ and $T \in \{R, \bar{S}\}$, hence $S_p^{\min}(\mathcal{N}_T) \ge \ln A(p) / (1 - p)$.
4. **Explicit entangled input and rank-8 joint spectrum**: construction of $\Psi \propto \sum_{j=1}^4 \sqrt{(w_R)_j (w_{\bar{S}})_j}\, |j\rangle \otimes |j\rangle$, exact rational evaluation of $322\,\sigma = 322\,(\mathcal{N}_R \otimes \mathcal{N}_{\bar{S}})(\Psi\Psi^*)$, explicit $9 \times 9$ unitary eigenbasis with spectrum $\{0, 5/46, 5/46, 18/161, 18/161, 51/322, 51/322, 39/322, 39/322\}$, upper bound $S_p^{\min}(\mathcal{N}_R \otimes \mathcal{N}_{\bar{S}}) \le \ln B(p) / (1 - p)$, and reduction of Theorem 1 to $A(p)^2 > B(p)$.
5. **Both independent Section 6 proofs of $A(p)^2 > B(p)$ on $(0, 1/22]$**:
   - **Section 6.1 (Staircase argument)**: exact integer-power enclosures on the paper's 10-point rational partition $0, \frac{1}{100}, \frac{1}{50}, \frac{3}{100}, \frac{7}{200}, \frac{1}{25}, \frac{21}{500}, \frac{11}{250}, \frac{9}{200}, \frac{1}{22}$.
   - **Section 6.2 (Derivative argument)**: elementary $\operatorname{artanh}$ logarithm enclosures showing $D'(p) < 0$ throughout $[0, 1/22]$ where $D(p) = A(p)^2 - B(p)$, together with $D(1/22) > 0$.

## Modules

- `Papers/arxiv_2608_17376.lean` — Public umbrella re-exporting all five modules.
- `Papers/arxiv_2608_17376/QuantumDefs.lean` — Quantum channel Choi representation, partial transpose, Rényi entropy `renyiEntropy`, `minOutputRenyiEntropy`, Lemmas 2, 3, and 5, and spectral lift.
- `Papers/arxiv_2608_17376/Channels.lean` — Eisenstein ring `ZOmega`, CHLMW subspaces `subspaceR` and `subspaceSbar` (Appendix A), projections `projR` and `projSbar`, marginals, CPTP channels `channelR`, `channelSbar`, `jointChannel`, and local real-orthogonal symmetry.
- `Papers/arxiv_2608_17376/FloorCapCert.lean` — Exact `ℤ[ω]` Cholesky + sparse diagonal-dominance PSD checker, all 8 certified PPT witness inequalities, Proposition 4 (`prop_floorcap_R`, `prop_floorcap_Sbar`), and Section 4 single-channel entropy lower bounds via `A`.
- `Papers/arxiv_2608_17376/JointSpectrum.lean` — Entangled state `psiVec`, exact rational joint output `jointOutput`, orthogonal diagonalization `jointUnitary9`, characteristic polynomial `charpoly_jointOutput`, `B`, `minOutputRenyiEntropy_joint_le`, and master reduction `additivity_violation_of_A_sq_gt_B`.
- `Papers/arxiv_2608_17376/IntervalProofs.lean` — Section 6.1 staircase (`master_ineq_staircase`), Section 6.2 derivative (`master_ineq_derivative`), Theorem 1 (`renyi_additivity_violation`, `renyi_additivity_violation_via_derivative`), and non-vacuity witness (`witness_nonvacuity`).

## Main Results Map

All declarations live in `namespace Papers.arxiv_2608_17376`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1 (`thm:main`, `main.tex:127-136`) | `renyi_additivity_violation`, `renyi_additivity_violation_via_derivative` |
| Section 2 channels & Appendix A subspaces (`main.tex:157-199, 670-700`) | `subspaceR`, `subspaceSbar`, `projR`, `projSbar`, `channelR`, `channelSbar`, `jointChannel`, `channelR_isDensityMatrix`, `channelSbar_isDensityMatrix`, `jointChannel_isDensityMatrix` |
| Lemma 2 (`lem:product`, `main.tex:215-229`) | `product_expectation_eq_channel_element` |
| Lemma 3 (`lem:decomp`, `main.tex:232-251`) | `product_expectation_ge_of_decomp` |
| Proposition 4 (`prop:floorcap`, `main.tex:277-304`) | `prop_floorcap_R`, `prop_floorcap_Sbar` |
| Lemma 5 (`lem:envelope`, `main.tex:315-344`) | `rpow_sum_three_ge_extreme`, `trace_rpow_ge_of_eigenvalue_bounds_fin3` |
| Section 4 single-channel entropy bounds (`eq:A`, `eq:Smin-lower`, `main.tex:346-358`) | `A`, `trace_rpow_channelR_ge_A`, `trace_rpow_channelSbar_ge_A`, `minOutputRenyiEntropy_channelR_ge`, `minOutputRenyiEntropy_channelSbar_ge` |
| Section 5 entangled input, rank-8 spectrum & master reduction (`eq:B`, `eq:Smin-upper`, `eq:master`, `main.tex:363-402`) | `psiVec`, `jointOutput`, `jointOutput_apply`, `charpoly_jointOutput`, `trace_rpow_jointOutput_eq_B`, `B`, `minOutputRenyiEntropy_joint_le`, `additivity_violation_of_A_sq_gt_B` |
| Section 6.1 staircase argument (`main.tex:426-447`) | `master_ineq_staircase` |
| Section 6.2 derivative argument (`main.tex:449-460`) | `two_mul_le_log_div`, `log_div_le_two_mul_add`, `D'_neg_on_Icc`, `D_endpoint_pos`, `master_ineq_derivative` |
| Non-degenerate joint-hypothesis witness | `witness_nonvacuity` |

## Upstream Library Reuse

- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.isDensityMatrix_pureState`, `Cslib.Quantum.posSemidef_pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`)
- `Mathlib.Analysis.Matrix.{Order,PosDef,Spectrum,HermitianFunctionalCalculus}` (`Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.trace_cfc`, `CFC.rpow`)
- `TauCeti.Analysis.Matrix.FunctionalCalculus` (`Matrix.IsHermitian.cfc_mul_eq_mul_cfc`, `Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul`)
