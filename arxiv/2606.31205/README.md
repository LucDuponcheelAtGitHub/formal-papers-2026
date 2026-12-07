# Cumulant-based quantum relative Rényi functional

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Atirat Meunson and Tanapat Deesuwan, *"Cumulant-based quantum relative Rényi functional"* (`arXiv:2606.31205v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cumulant-based quantum relative Rényi functional*
- **Author(s)**: Atirat Meunson, Tanapat Deesuwan
- **Copyright**: Copyright © 2026 Atirat Meunson, Tanapat Deesuwan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31205 (`arXiv:2606.31205v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 15 in Section 8.1 (QDPI at $\alpha = 0$ for regularized relative quantumness under commutativity-preserving channels) is formalized as an open `Prop` predicate `CoPQDPIConjecture`.

## Scope

- **Covered material**: All mathematical definitions, propositions, theorems, corollaries, examples, and analytical remarks in Sections 2–8.1 and Appendix A of `arXiv:2606.31205v1`, stated on finite-dimensional complex matrices (`Matrix n n ℂ`) using shared library carriers (`Matrix.IsDensityMatrix`, `Matrix.relativeEntropy`, `Matrix.schattenNorm`, `Matrix.IsCPTP`, support compressions, Peierls–Bogoliubov, and Golden–Thompson).
- **Conjecture 15 coverage**: For `CoPQDPIConjecture`, the nonnegativity lower bound $Q(\mathcal{N}(\rho_\varepsilon) \| \mathcal{N}(\sigma_\varepsilon)) \ge 0$ is proved unconditionally for all CPTP channels, and the full monotonicity inequality is verified analytically for unitary and completely decohering (diagonal dephasing) channels.
- **Empirical simulations and figures**: Sections 8.2–8.3 and Appendix B consist of Monte Carlo numerical simulations and scatter plots providing empirical support for Conjecture 15.
- **Statement discrepancies**: Two minor statement discrepancies in `arXiv:2606.31205v1` (the finite radius of convergence of the Section 4 cumulant power series, and the trace of $\sigma' = \mathbb{I}/(2d)$ in Section 6 Example 1) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Layout

All declarations are exported via [`Papers/arxiv_2606_31205.lean`](Papers/arxiv_2606_31205/) inside `namespace Papers.arxiv_2606_31205`:

| Paper Section | Module | Main Contents |
| :--- | :--- | :--- |
| Sections 2–4, Appendix A | [`Defs.lean`](Papers/arxiv_2606_31205/Defs.lean) | Support condition and `IsAdmissiblePair`; classical entropies and Appendix A CGF derivations; `petzRenyiDiv`, `sandwichedRenyiDiv`; `cuQGenFun`, `cuQCGF`, `cuQRenyiReal`, `cuQRenyi`, `regState`, `regCuQRenyi`; non-commutative cumulants `cuQCumulant`, local Taylor expansions (`exists_radius_hasSum_cuQCGF`, `exists_radius_hasSum_cuQRenyiReal`), and second-order asymptotics (`cuQRenyiReal_asymptotic_one`). |
| Section 4 | [`RegularizationLimit.lean`](Papers/arxiv_2606_31205/RegularizationLimit.lean) | Regularization recovery limits as $\varepsilon \to 0^+$ for all admissible pairs, including rank-deficient pairs with strict support inclusion (`tendsto_cuQGenFun_regState_zero_right`, `tendsto_regCuQRenyi_zero_right`). |
| Section 5 | [`PathIntegral.lean`](Papers/arxiv_2606_31205/PathIntegral.lean) | Transition probabilities, overlap phases, effective action, arbitrary orthonormal eigenbases (`IsOrthonormalEigenbasis`, `exists_common_isOrthonormalEigenbasis_of_commute`), and cyclic sum `pathIntegralSumOfBasis` (plus canonical specialization `pathIntegralSum`); Theorem 1 path-integral-like representation (`tendsto_pathIntegralSumOfBasis`, `cuQRenyiReal_eq_pathIntegralOfBasis_lim`, `cuQRenyi_eq_pathIntegralOfBasis_lim`); commuting degeneration remark (`pathIntegralSumOfBasis_eq_of_common_basis`, `exists_common_basis_pathIntegral_collapse_of_commute`). |
| Section 6 | [`AnalyticalProperties.lean`](Papers/arxiv_2606_31205/AnalyticalProperties.lean) | Lemma 1 Schatten–Hölder bounds; Proposition 2 and Corollary 3 continuity (full-rank and regularized); Proposition 4 normalization and Example 1 scaling evaluations; Proposition 5 unitary invariance; Proposition 6 tensor-product additivity; Proposition 7 and remark on direct-sum Kolmogorov–Nagumo means; Proposition 8 Umegaki limit $\alpha \to 1^+$; Proposition 9 commuting reduction to Petz Rényi divergence; Theorem 10 positivity and sharp vanishing characterization; Theorem 11 monotonicity in $\alpha > 1$. |
| Sections 7 and 8.1 | [`RelativeQuantumness.lean`](Papers/arxiv_2606_31205/RelativeQuantumness.lean) | Corollary 12 global monotonicity on $\mathbb{R} \setminus \{1\}$ via exponential tilting (`hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq`, `monotoneOn_regCuQRenyi`, `strictMonoOn_regCuQRenyi_of_ne`); Theorem 13 order-zero nonpositivity (`regCuQRenyi_zero_nonpos`); Theorem 14 exact commutativity characterization of regularized relative quantumness (`regRelativeQuantumness_eq_zero_iff`, `regRelativeQuantumness_pos_iff`) and its equal-kernel generalization; Definition 4 `IsCoPChannel`, unconditional CPTP nonnegativity (`relativeQuantumness_cptp_regState_nonneg`), Conjecture 15 (`CoPQDPIConjecture`), and unitary, depolarizing, and diagonal-dephasing CoP channel families. |
| Sections 4–8 (witnesses & errata) | [`WitnessesAndErrata.lean`](Papers/arxiv_2606_31205/WitnessesAndErrata.lean) | Compiling counterexamples for the two `arXiv:2606.31205v1` discrepancies (`not_summable_cuQCGF_series_of_pi_div_two_lt`, `exists_posDef_pair_not_summable_cumulant_series`, `rescaled_half_one_not_densityMatrix`) and joint non-commuting full-rank, rank-deficient, and commuting opposite-order eigenbasis witnesses across all main theorems. |

## Supporting Library Modules

This formalization builds directly on reusable quantum-information and matrix-analysis prerequisites in `PaperLib`:
- `PaperLib.InformationTheory.QuantumEntropy.TraceInequalities` — finite-matrix Schatten–Hölder trace inequalities and the Peierls–Bogoliubov inequality with exact equality characterization.
- `PaperLib.InformationTheory.QuantumEntropy.GoldenThompson` — Araki–Lieb–Thirring spectral log-majorization, Cohen monotonicity, matrix Lie–Trotter and Strang Lie–Trotter product formulas, and the Golden–Thompson inequality with exact commutativity equality characterization.
- `PaperLib.InformationTheory.QuantumEntropy.Gibbs`, `PaperLib.InformationTheory.QuantumEntropy.Multipartite`, `PaperLib.Analysis.Matrix.SchattenNorm`, and `PaperLib.Analysis.OperatorSpace.LindbladGenerator`.

## Formalization Notes

All citations below refer strictly to the compiled LaTeX source of `arXiv:2606.31205v1` (Atirat Meunson and Tanapat Deesuwan, *"Cumulant-based quantum relative Rényi functional"*).

### 1. Finite radius of convergence of the cumulant power series (Section 4)

- **Source location (`arXiv:2606.31205v1`)**: `section04.tex`, lines 140–168 (cumulant-generating-function and cumulant expansion equations).
- **Discrepancy**: From the real-analyticity of $\mathcal{F}_{\rho,\sigma}(\tau) = \ln \operatorname{Tr}(\rho e^{\tau \Delta\Xi})$ on $\mathbb{R}$, the paper writes the Taylor expansion
  $$\mathcal{F}_{\rho,\sigma}(\tau) = \sum_{n=1}^{\infty} \frac{\tau^n}{n!} C_n(\Delta\Xi)_\rho$$
  and substitutes $\tau = \alpha - 1$ for $\alpha > 1$ to write
  $$S_\alpha^Q(\rho\|\sigma) = \sum_{n=1}^{\infty} \frac{(\alpha - 1)^{n-1}}{n!} C_n(\Delta\Xi)_\rho$$
  without a radius-of-convergence condition on $|\tau|$ or $|\alpha - 1|$. Because $\operatorname{Tr}(\rho e^{z \Delta\Xi})$ is a finite positive linear combination of exponentials, it is entire and strictly positive on $\mathbb{R}$, so $\mathcal{F}_{\rho,\sigma}$ is real-analytic everywhere on $\mathbb{R}$; however, whenever $\Delta\Xi|_{\operatorname{supp}(\rho)}$ has at least two distinct eigenvalues, $\operatorname{Tr}(\rho e^{z \Delta\Xi})$ has zeros off the real axis in $\mathbb{C}$, which create branch singularities of $\ln \operatorname{Tr}(\rho e^{z \Delta\Xi})$ at finite distance from $0$ and restrict the Maclaurin series to a finite radius of convergence.
- **Counterexample (`WitnessesAndErrata.lean`)**: For the full-rank qubit density matrices
  $$\rho = \tfrac{1}{2} I_2, \qquad \sigma = \operatorname{diag}\!\left(\frac{e}{2 \cosh 1},\, \frac{e^{-1}}{2 \cosh 1}\right)$$
  (`halfEyeTwo` and `coshBiasState`, verified full-rank and admissible in `isAdmissiblePair_halfEyeTwo_coshBiasState`), one has
  $$\mathcal{F}_{\rho,\sigma}(\tau) = \tau \ln(\cosh 1) + \ln(\cosh \tau)$$
  (`cuQCGF_halfEyeTwo_coshBiasState`). Because $\cosh(i\pi/2) = 0$, the Maclaurin cumulant series of $\mathcal{F}_{\rho,\sigma}(\tau)$ diverges for every real $\tau$ with $|\tau| > \pi/2$ (`not_summable_cuQCGF_series_of_pi_div_two_lt`). In particular, at $\tau = 2$ (corresponding to $\alpha = 3 > 1$), both the $\mathcal{F}_{\rho,\sigma}$ and $S_\alpha^Q(\rho\|\sigma)$ cumulant series fail to converge (`exists_posDef_pair_not_summable_cumulant_series`).
- **Repaired statements (`Defs.lean`)**: `exists_radius_hasSum_cuQCGF` and `exists_radius_hasSum_cuQRenyiReal` establish the cumulant series expansions within a positive convergence radius $|\tau| < R$ and $0 < |\alpha - 1| < R$, while `cuQRenyiReal_asymptotic_one` establishes the second-order asymptotic expansion as $\alpha \to 1$.

### 2. Trace normalization of $\sigma' = \mathbb{I}/(2d)$ in the scaling example (Section 6)

- **Source location (`arXiv:2606.31205v1`)**: `section06.tex`, lines 388–395, Example 1.
- **Discrepancy**: Starting from the unnormalized operators $\rho = \mathbb{I}$ and $\sigma = \mathbb{I}/2$ on a $d$-dimensional Hilbert space, the example writes: *"Upon rescaling to density operators $\rho' = \mathbb{I}/d$ and $\sigma' = \mathbb{I}/(2d)$, one obtains $S_\alpha^Q(\rho'\|\sigma') = \ln 2$."* However, $\operatorname{Tr}(\mathbb{I}/(2d)) = 1/2 \neq 1$, so $\sigma'$ is not a unit-trace density operator. Under the paper's Definition 3 / Eq. (31), $(\rho', \sigma') \notin \mathcal{R}$ and therefore $S_\alpha^Q(\rho'\|\sigma') = +\infty$; conversely, normalizing each operator by its own trace gives $\rho' = \sigma' = \mathbb{I}/d \in \mathcal{D}(\mathcal{H})$ with $S_\alpha^Q(\mathbb{I}/d \| \mathbb{I}/d) = 0$.
- **Counterexample and repaired statements (`WitnessesAndErrata.lean`, `AnalyticalProperties.lean`)**: `rescaled_half_one_not_densityMatrix` proves on every nonempty finite index type `n` and every $\alpha \neq 1$ that `d⁻¹ • 1` is a density matrix, `(2 * d)⁻¹ • 1` has trace `1/2` (hence fails `IsDensityMatrix` and `IsAdmissiblePair`, yielding `cuQRenyi α (d⁻¹ • 1) ((2 * d)⁻¹ • 1) = ⊤`), while the raw generating-functional expression evaluates to `cuQRenyiReal α (d⁻¹ • 1) ((2 * d)⁻¹ • 1) = Real.log 2` (`cuQRenyiReal_rescaled_half_one`), and proper unit-trace normalization yields `cuQRenyi α (d⁻¹ • 1) (d⁻¹ • 1) = 0`.
