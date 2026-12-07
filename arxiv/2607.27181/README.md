# Reconfigurable Optical Platform for One-way Quantum Communication Complexity (`arXiv:2607.27181`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical theorems, lemmas, corollaries, and quantum
linear-operator identities from *Reconfigurable Optical Platform for One-way Quantum Communication
Complexity* (`arXiv:2607.27181`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Reconfigurable Optical Platform for One-way Quantum Communication Complexity*
- **Author(s)**: Francesco Mazzoncini, Hugo Defienne, Romain Alléaume, Sylvain Gigan
- **Copyright**: Copyright © 2026 Francesco Mazzoncini, Hugo Defienne, Romain Alléaume, Sylvain Gigan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27181 (`arXiv:2607.27181v1`); arXiv:2607.27181
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers **100%** of the compiled mathematical statements and proofs in
`main.tex` (both Main Text and Supplementary Material):

- **Main text §2.1.1 (Theorem 1)**: Explicit `d`-bit one-way public-coin classical protocol for the
  `n`-dimensional `β`-Partial Matching (`βPM`) problem (`m = β n ≥ 1`, `2m ≤ n`, `d ≤ n`) achieving
  worst-case error probability at most `ε_{βPM}(d)`, together with a realization inside
  `Cslib.Communication.PublicCoin`.
- **Supplementary Material §2**: Exact action of Bob's `2m × n` linear decoding operator
  `L_{βPM}(M, ω) = P^(ω) H P^(M)` (`P^(ω) = G P̃^(ω)`) on Alice's coherent-state amplitude vector
  `(α / √n)(-1)^{x_i}`, concentrating `2m|α|²/n` intensity in the `H` detection region when
  `ω = z(x, M)` and in the `V` region when `ω = ¬z(x, M)`.
- **Main text §2.1.2 (Theorem 2) & Supplementary Material §4 (Theorem 1, Lemmas 1–4, Corollary 1)**:
  Unconditional proofs of the four supporting probability inequalities (Borell–TIS for maxima of
  i.i.d. Gaussians via the exact Gaussian logarithmic Sobolev inequality and Herbst argument,
  Kamath's lower bound on `E[max_i X_i]`, Lévy's concentration inequality on `S^{N-1}` for random
  subspace projections, and Laurent–Massart's chi-square upper-tail inequality), the worst-case
  error-probability upper bound `ε_VS(d, n)` for the explicit `d`-bit one-way classical protocol
  `π_VS` solving Vector in a Subspace (`VS`), and the closed-form sufficient communication cost.

The remaining experimental, hardware-calibration, and numerical-simulation sections of the source
paper (SLM/DMD optical bench implementation, transmission-matrix calibration, EMCCD camera noise
modeling, and empirical plots) do not state additional mathematical theorems and are outside the
scope of formal proof.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2607_27181.lean](Papers/arxiv_2607_27181/) | Top-level re-export umbrella for `Papers.arxiv_2607_27181`. |
| [Defs.lean](Papers/arxiv_2607_27181/Defs.lean) | `OneWayPublicCoinProtocol` (+ `Cslib.Communication.Protocol` bridge), `BetaMatching`, `BetaPMValid`, `BetaPMRelation`, `epsBetaPM`, `betaPMOperator`, `VSPromise`, `VSRelation`, `vsProtocol`, `vsThreshold`, `vsXParam`, `epsVS`, and closed-form Corollary 1 parameters. |
| [BetaPM.lean](Papers/arxiv_2607_27181/BetaPM.lean) | Main text Theorem 1 (`betaPM_classical_protocol_error_le`), `Cslib.Communication.PublicCoin` bridge (`betaPM_cslib_publicCoin_solves`), Supplementary §2 decoding operator intensity theorems (`betaPMOperator_intensities_of_eq`, `betaPMOperator_intensities_of_neg`), and `betaPM_nonvacuity_witness`. |
| [GaussianLSI.lean](Papers/arxiv_2607_27181/GaussianLSI.lean) | Exact Gaussian logarithmic Sobolev inequality (`gaussian_log_sobolev_of_bounded`) and Herbst sub-Gaussian MGF bound (`herbst_mgf_le`) on `(Fin m → ℝ, N(0, 1)^{⊗ m})`. |
| [BorellTIS.lean](Papers/arxiv_2607_27181/BorellTIS.lean) | Supplementary Lemma 1 (`borell_tis_max_gaussian`): Borell–TIS lower-tail concentration for maxima of i.i.d. centered Gaussians. |
| [KamathMax.lean](Papers/arxiv_2607_27181/KamathMax.lean) | Supplementary Lemma 2 (`kamath_expectation_max_gaussian`): Kamath's lower bound on the expected maximum of i.i.d. centered Gaussians. |
| [SphereChiSquare.lean](Papers/arxiv_2607_27181/SphereChiSquare.lean) | Supplementary Lemma 3 (`levy_subspace_projection`) and Supplementary Lemma 4 (`chi_square_upper_tail`), together with the exact Beta distribution of spherical subspace projections (`hasLaw_norm_sq_starProjection_uniformSphere`). |
| [VectorInSubspace.lean](Papers/arxiv_2607_27181/VectorInSubspace.lean) | Main text Theorem 2 / Supplementary Theorem 1 (`vs_classical_protocol_error_le`), Supplementary Corollary 1 (`vs_closed_form_sufficient_cost`), and `vs_nonvacuity_witness`. |

## Source-to-Lean Correspondence

| Source Claim (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2607_27181`) |
| :--- | :--- |
| Main text Theorem 1 (`theo:betapm_communication`, `main.tex:251-259`) | `betaPM_classical_protocol_error_le`, `betaPM_cslib_publicCoin_solves` (`BetaPM.lean`) |
| Supplementary Material §2 (`supp:section: bpm_protocol`, `main.tex:821-896`) | `permMatchingMatrix_mulVec`, `hadamard_permMatching_mulVec`, `betaPMOperator_mulVec_H_norm_sq`, `betaPMOperator_mulVec_V_norm_sq`, `betaPMOperator_intensities_of_eq`, `betaPMOperator_intensities_of_neg` (`BetaPM.lean`) |
| Supplementary Lemma 1 (`supp:lemma:Borel-Tis`, `main.tex:1014-1021`) | `borell_tis_max_gaussian` (`BorellTIS.lean`) |
| Supplementary Lemma 2 (`supp:lemma:Emax`, `main.tex:1023-1030`) | `kamath_expectation_max_gaussian` (`KamathMax.lean`) |
| Supplementary Lemma 3 (`supp:lemma:Levy`, `main.tex:1034-1048`) | `levy_subspace_projection` (`SphereChiSquare.lean`) |
| Supplementary Lemma 4 (`supp:lemma:chi_square_tail`, `main.tex:1052-1059`) | `chi_square_upper_tail` (`SphereChiSquare.lean`) |
| Main text Theorem 2 / Supplementary Theorem 1 (`theo:VS_communication` / `supp:theo:VS_communication`, `main.tex:279-306,979-1006`) | `vs_classical_protocol_error_le` (`VectorInSubspace.lean`) |
| Supplementary Corollary 1 (`supp:cor:VS_closed_form`, `main.tex:1239-1275`) | `vs_closed_form_sufficient_cost` (`VectorInSubspace.lean`) |

## Upstream Carriers Reused

- **Mathlib**: `EuclideanSpace`, `Submodule.starProjection`, `Submodule.orthogonalProjectionOnto`,
  `Matrix`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`,
  `ProbabilityTheory.betaMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`,
  `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.IsGaussian.map_rotation_eq_self`,
  `ContinuousLinearMap.rotation`, `CFC.sqrt_unique`.
- **TauCeti**: `TauCeti.Probability.chiSquaredMeasure`, `TauCeti.Probability.uniformSphereMeasure`,
  `TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm`,
  `TauCeti.Probability.map_sum_sq_pi_gaussianReal`,
  `TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal`,
  `TauCeti.Probability.integral_abs_gaussianReal`, `TauCeti.Probability.cdf_gaussianReal_*`,
  `TauCeti.integral_integral_update_pi`, `TauCeti.norm_smul_sphereDirection`,
  `TauCeti.sphereDirection_smul_of_pos`.
- **Cslib & CslibFrontier**: `Cslib.BitString`, `Cslib.Communication.Protocol`,
  `Cslib.Communication.PublicCoin`, `Cslib.Probability.PMF.uniformOfFintype`,
  `BitString.equivFin`.
