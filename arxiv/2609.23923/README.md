# Improved Leading Coefficient in the Individual Berezin–Li–Yau Bound via Energy Orthogonality (`arXiv:2609.23923v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the paper by **Yifan Wang** and **Hehu Xie**.

## Source & Attribution

- **Title**: *Improved leading coefficient in the individual Berezin-Li-Yau bound via energy orthogonality*
- **Authors**: Yifan Wang (School of Statistics and Mathematics, Central University of Finance and Economics) and Hehu Xie (Academy of Mathematics and Systems Science, Chinese Academy of Sciences; University of Chinese Academy of Sciences)
- **Source**: [https://arxiv.org/abs/2609.23923v1](https://arxiv.org/abs/2609.23923v1) (`arXiv:2609.23923v1`, `math.AP`, publication date 2026-09-20)
- **Source Dedication / License**: CC0 1.0 Universal (Public Domain Dedication) — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer & Adaptation Notice**: Pursuant to Section 4(c) of CC0 1.0 Universal, the source work is provided as-is without warranty of any kind. The Lean 4 modules, and `README.md` in this directory are an AI-generated formalization adapted from the source preprint above, provided without warranty, and do not imply endorsement by the authors.

## Scope

- **Mathematical scope**: Complete formalization of every theorem, proposition, lemma, remark, main bound, and numerical table entry in the paper (Sections 1–5). In particular, the Dirichlet Laplacian spectral theory is developed directly on $W^{1,2}_0(\Omega)$ for arbitrary nonempty finite-measure open subsets $\Omega \subseteq \mathbb{R}^n$ without boundedness or boundary-regularity hypotheses (`TauCeti.W1p0.isCompactOperator_valueL_of_measure_ne_top`, `TauCeti.PDE.exists_hilbertBasis_dirichletVariationalEigenvalue`).
- **Canonical carriers**: Open sets $\Omega : \mathrm{Opens}\,(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n))$, zero-boundary Sobolev space $W^{1,2}_0(\Omega) = \mathrm{TauCeti.W1p0}\;\mathrm{volume}\;\Omega\;2$, Courant–Fischer variational Dirichlet eigenvalues `TauCeti.PDE.dirichletVariationalEigenvalue`, and the unitary angular-frequency Bochner–Plancherel transform `MeasureTheory.bochnerFourier` / `MeasureTheory.Lp.bochnerPlancherelEquiv`.

## Module Architecture

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2609_23923.lean`](Papers/arxiv_2609_23923/) | 93 | Umbrella re-export module for `Papers.arxiv_2609_23923`. |
| [`Bathtub.lean`](Papers/arxiv_2609_23923/Bathtub.lean) | 1018 | Euclidean Weyl/volume constants ($\omega_n$, $C_n$, $\alpha_n$), radial-envelope bathtub principle in `[0, ∞]` and finite-radius forms, equality characterization, piecewise radial frequency cap, and exact polar ball mass/second-moment formulas. |
| [`Constants.lean`](Papers/arxiv_2609_23923/Constants.lean) | 970 | Higher-dimensional ($n \ge 3$) and two-dimensional ($n = 2$) scalar equations, unique roots $x_n, y_2 > 1$, capacity factors $K_n$, coefficients $c_n \in (n/(n+2), 1)$, $n = 4$ closed form, high-precision enclosure of $c_2$, and Table 1 numerical bounds. |
| [`Envelope.lean`](Papers/arxiv_2609_23923/Envelope.lean) | 1463 | Zero-extended unitary Fourier transform on $W^{1,2}_0(\Omega)$, Plancherel mass and Dirichlet-energy second-moment identities, complete Dirichlet eigenbasis, Fourier spectral density $F_k$, energy-orthogonal gradients $e_j = \nabla \phi_j / \sqrt{\lambda_j}$, weak integration by parts, radial cap (Proposition 3.1), and zero-mean refinement (Remark 3.3). |
| [`VariationalClosure.lean`](Papers/arxiv_2609_23923/VariationalClosure.lean) | 755 | Classical Berezin–Li–Yau moment closure and equality characterization, Pólya sub-threshold regime, super-threshold higher-dimensional and two-dimensional variational closures, strict moment gap at the classical Li–Yau value, and critical ball-indicator sharpness. |
| [`MainBounds.lean`](Papers/arxiv_2609_23923/MainBounds.lean) | 501 | Main volume-only eigenvalue lower bounds: classical Berezin–Li–Yau sum and individual inequalities, Theorems 4.1 and 4.2, unified $n \ge 2$ bound and strict comparison, `IsOpen` set-level interface, unit cube witness, and unbounded finite-measure shrinking-balls witnesses. |

## Source-to-Lean Correspondence

| Source item | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1): Weyl constant $C_n = (2\pi)^2 \omega_n^{-2/n}$ | `Bathtub.lean` | `Papers.arxiv_2609_23923.unitBallVolume`, `Papers.arxiv_2609_23923.weylConstant`, `Papers.arxiv_2609_23923.weylConstant_two` |
| Section 1, Eqs. (1.3)–(1.4): classical Berezin–Li–Yau sum and individual bounds | `MainBounds.lean` | `Papers.arxiv_2609_23923.berezin_li_yau_eigenvalue_sum_bound`, `Papers.arxiv_2609_23923.berezin_li_yau_individual_bound` |
| Section 1, Eq. (1.5) & Section 5: unified bound $\lambda_k(\Omega) \ge c_n C_n |\Omega|^{-2/n} k^{2/n}$ with $\frac{n}{n+2} < c_n < 1$ | `MainBounds.lean` | `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_improved_li_yau`, `Papers.arxiv_2609_23923.strict_lt_improved_li_yau_individual_bound`, `Papers.arxiv_2609_23923.universal_improvement_all_dimensions`, `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ofSet_ge_improved_li_yau` |
| Section 2, Eqs. (2.1)–(2.4): Dirichlet eigenbasis, zero-extended Fourier transform, $F_k$, and Plancherel mass/energy identities | `Envelope.lean` | `Papers.arxiv_2609_23923.IsDirichletEigenbasis`, `Papers.arxiv_2609_23923.exists_isDirichletEigenbasis`, `Papers.arxiv_2609_23923.zeroExtendReal`, `Papers.arxiv_2609_23923.dirichletFourier`, `Papers.arxiv_2609_23923.fourierSpectralDensity`, `Papers.arxiv_2609_23923.integral_fourierSpectralDensity`, `Papers.arxiv_2609_23923.integral_norm_sq_mul_fourierSpectralDensity` |
| Section 2, Lemma 2.1 & Eq. (2.8): bathtub principle under a radial envelope ($R \in [0, \infty]$) | `Bathtub.lean` | `Papers.arxiv_2609_23923.bathtub_radial_envelope`, `Papers.arxiv_2609_23923.bathtub_radial_envelope_of_antitoneOn`, `Papers.arxiv_2609_23923.bathtub_radial_envelope_unitDisk_witness` |
| Section 2, Remarks 2.2 & 2.3: finite filling radius under strict capacity and a.e. equality characterization | `Bathtub.lean` | `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius`, `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius_of_antitoneOn`, `Papers.arxiv_2609_23923.bathtub_radial_envelope_eq_iff` |
| Section 3, Proposition 3.1 & Eq. (3.1): radial frequency envelope projection estimate | `Envelope.lean`, `Bathtub.lean` | `Papers.arxiv_2609_23923.radialFrequencyEnvelope`, `Papers.arxiv_2609_23923.fourierSpectralDensity_le_radialFrequencyEnvelope`, `Papers.arxiv_2609_23923.ae_fourierSpectralDensity_le_radialFrequencyEnvelope` |
| Section 3, Eqs. (3.2)–(3.3): constant $L^2$ Bessel cap, orthonormal energy gradients, and weak integration by parts | `Envelope.lean` | `Papers.arxiv_2609_23923.energyGradMode`, `Papers.arxiv_2609_23923.orthonormal_energyGradMode`, `Papers.arxiv_2609_23923.mul_dirichletFourier_eq_neg_div_norm_sq_gradient_integral`, `Papers.arxiv_2609_23923.fourierSpectralDensity_le_const`, `Papers.arxiv_2609_23923.fourierSpectralDensity_le_energy_cap` |
| Section 3, Remark 3.3 & Eq. (3.4): zero-mean gradient identity and sharper nonradial envelope | `Envelope.lean` | `Papers.arxiv_2609_23923.setIntegral_gradient_eq_zero`, `Papers.arxiv_2609_23923.domainFourierFactor`, `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope`, `Papers.arxiv_2609_23923.fourierSpectralDensity_le_zeroMeanFrequencyEnvelope`, `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope_le_radialFrequencyEnvelope` |
| Section 4, Eqs. (4.1)–(4.3), (4.7)–(4.10): scale factor $\alpha_n$, higher-dimensional root $x_n$, $K_n$, $c_n$, and polar moment formulas | `Bathtub.lean`, `Constants.lean`, `VariationalClosure.lean` | `Papers.arxiv_2609_23923.volumeScaleFactor`, `Papers.arxiv_2609_23923.highDimPoly`, `Papers.arxiv_2609_23923.existsUnique_highDimRoot`, `Papers.arxiv_2609_23923.highDimRoot`, `Papers.arxiv_2609_23923.highDimPoly_nonpos_iff_le_highDimRoot`, `Papers.arxiv_2609_23923.highDimCapacityFactor`, `Papers.arxiv_2609_23923.highDimCoeff`, `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_highDim`, `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_highDim`, `Papers.arxiv_2609_23923.sum_dirichletVariationalEigenvalue_le_mul` |
| Section 4.1, Theorem 4.1 & Eqs. (4.4)–(4.5): universal improvement in dimensions $n \ge 3$ and strict comparison $n/(n+2) < c_n < 1$ | `Constants.lean`, `VariationalClosure.lean`, `MainBounds.lean` | `Papers.arxiv_2609_23923.highDimCoeff_mem_Ioo`, `Papers.arxiv_2609_23923.highDim_variational_closure`, `Papers.arxiv_2609_23923.strict_moment_gap_at_liYau_bound`, `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_highDim`, `Papers.arxiv_2609_23923.universal_improvement_high_dimensions` |
| Section 4.2, Theorem 4.2 & Eqs. (4.11)–(4.15): critical two-dimensional logarithmic root $y_2$, $K_2$, $c_2 = 0.5383068077\ldots$, relative gain $\approx 7.66\%$, and 2D theorem | `Bathtub.lean`, `Constants.lean`, `VariationalClosure.lean`, `MainBounds.lean` | `Papers.arxiv_2609_23923.existsUnique_twoDimRoot`, `Papers.arxiv_2609_23923.twoDimRoot`, `Papers.arxiv_2609_23923.twoDimCapacityFactor`, `Papers.arxiv_2609_23923.twoDimCoeff`, `Papers.arxiv_2609_23923.twoDimCoeff_mem_Ioo`, `Papers.arxiv_2609_23923.abs_twoDimCoeff_sub_approx_lt`, `Papers.arxiv_2609_23923.relativeLiYauGain_two_bounds`, `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_twoDim`, `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_twoDim`, `Papers.arxiv_2609_23923.twoDim_variational_closure`, `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_twoDim`, `Papers.arxiv_2609_23923.universal_improvement_two_dimensions` |
| Section 4.3, Table 1: numerical values and decreasing relative gains for $n \in \{2, 3, 4, 5, 6, 8, 10\}$ | `Constants.lean` | `Papers.arxiv_2609_23923.table_constants_two`, `Papers.arxiv_2609_23923.table_constants_three`, `Papers.arxiv_2609_23923.table_constants_four`, `Papers.arxiv_2609_23923.table_constants_five`, `Papers.arxiv_2609_23923.table_constants_six`, `Papers.arxiv_2609_23923.table_constants_eight`, `Papers.arxiv_2609_23923.table_constants_ten`, `Papers.arxiv_2609_23923.table_constants_enclosures`, `Papers.arxiv_2609_23923.sampled_relativeLiYauGain_strict_decreasing` |
| Intended-domain and unbounded-domain witnesses | `VariationalClosure.lean`, `MainBounds.lean` | `Papers.arxiv_2609_23923.improved_li_yau_variational_closure_sharp`, `Papers.arxiv_2609_23923.unitCube_improved_li_yau_witness`, `Papers.arxiv_2609_23923.unboundedDomain_improved_li_yau_witness`, `Papers.arxiv_2609_23923.unboundedDomain_twoDim_improved_li_yau_witness` |

## Verification

```bash
lake build PaperLib.Analysis.Spectral.DirichletMaxMin
lake exe runLinter --no-build PaperLib.Analysis.Spectral.DirichletMaxMin
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2609_23923
lake exe axioms --module PaperLib.Analysis.Spectral.DirichletMaxMin
```
