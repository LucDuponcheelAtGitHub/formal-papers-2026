# From Coefficients to Distributions: De Moivre and the Operational View of Probability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Labouriau, *"From Coefficients to Distributions: De~Moivre and the
Operational View of Probability"* (`arXiv:2605.25227v1`).

## Formalization Notes

Two typographical discrepancies appear in the compiled text of Section *"The pamphlet"* and
Appendix B of `arXiv:2605.25227v1` (`260523-DeMoivre-arXiv-V01.tex`):

1. **Symmetric normalizing factor (`260523-DeMoivre-arXiv-V01.tex`, Section *"The pamphlet"*,
   lines 125--127; Appendix B, line 685)**: The text states that De Moivre's ratio of the middle
   binomial coefficient to the total sum is $2B/\sqrt{nc}$, where $B = \sqrt{2\pi}$ and
   $c = 2\pi$ is the circumference of the unit circle, and concludes from substituting
   $B = \sqrt{2\pi}$ that the normalizing factor equals $1/\sqrt{\pi n/2}$.
   - **Note**: With $B = \sqrt{2\pi}$ and $c = 2\pi$, the literal expression
     $2B/\sqrt{nc}$ simplifies to $2/\sqrt{n}$, which differs from $1/\sqrt{\pi n/2}$ for every
     $n > 0$ (formalized counterexample:
     `Papers.arxiv_2605_25227.deMoivre_normalizing_factor_literal_ne`).
   - **Formalization**: As in De Moivre's *Approximatio* (reproduced in Figure 1, bottom left), the
     correct pre-substitution expression is $2/(B\sqrt{n}) = 2/\sqrt{nc}$, which equals
     $1/\sqrt{\pi n/2} = 1/\sqrt{2\pi(n/4)}$ for every $n > 0$
     (`Papers.arxiv_2605_25227.stirling_normalizing_factor_symmetric`).

2. **Mean parameter in the symmetric normal density identification
   (`260523-DeMoivre-arXiv-V01.tex`, Section *"The pamphlet"*, lines 140--146)**: The text states
   that
   $$\frac{1}{\sqrt{\pi n/2}} \exp\!\left(-\frac{2l^2}{n}\right)$$
   is *"the density of $\mathcal{N}(0,\,n/4)$ evaluated at the point $n/2 + l$"*.
   - **Note**: Evaluating the density of $\mathcal{N}(0, n/4)$ at $n/2 + l$ yields
     $\frac{1}{\sqrt{\pi n/2}} \exp(-2(n/2 + l)^2/n)$, which differs from
     $\frac{1}{\sqrt{\pi n/2}} \exp(-2l^2/n)$; for instance, at $n = 4$ and $l = 0$ the two values
     are $e^{-2}/\sqrt{2\pi}$ and $1/\sqrt{2\pi}$ (formalized counterexample:
     `Papers.arxiv_2605_25227.deMoivre_symmetric_density_mean_zero_counterexample`).
   - **Formalization**: The formula is the density of $\mathcal{N}(n/2, n/4)$ evaluated at $n/2 + l$,
     equivalently the density of $\mathcal{N}(0, n/4)$ evaluated at $l$
     (`Papers.arxiv_2605_25227.deMoivre_symmetric_density_eq_gaussianPDFReal`).

## Source & Attribution

- **Title**: *From Coefficients to Distributions: De~Moivre and the Operational View of Probability*
- **Author(s)**: R. Labouriau
- **Copyright**: Copyright © 2026 R. Labouriau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25227 (`arXiv:2605.25227v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All results are formalized in `namespace Papers.arxiv_2605_25227` and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two typographical discrepancies in the
compiled source of `arXiv:2605.25227v1` (in Section *"The pamphlet"* and Appendix B) are
documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_25227/Defs.lean` | De Moivre's *Approximatio* algebraic and normalizing identities, formalization notes counterexamples, and repaired Gaussian density identification (Section 1 & Appendix B); coefficient, PGF, characteristic function, and interval indicator probes (Section 2); standardized binomial and Gaussian distributional carriers on `𝓢(ℝ, ℝ)` and `𝓢'(ℝ, ℂ)` (Section 3); raw/centered/standardized moments, Schwartz polynomial multiplication and weak moments, exponential modulation and regularized characteristic functions, Cauchy classical first-moment divergence on `cauchyMeasure 0 1` vs. temperate growth and finite weak moments, consistency of measure-theoretic and distributional expectation, finite-support and full M-determinacy of the binomial distribution among all probability measures on `ℝ`, and global convergence of the Gaussian moment generating function (Sections 4--6). |
| `Papers/arxiv_2605_25227/BulkRiemann.lean` | Appendix A Steps 1--3: local Gaussian approximation for the binomial weights (both additive and multiplicative relative-error forms on `\|x_k\| ≤ M` using `PaperLib.Probability.CentralLimitTheorem.BinomialLocal`), Schwartz rapid decay `\|φ(x)\| ≤ C_N (1 + \|x\|)^{-N}`, Chebyshev tail estimate `∑_{\|x_k\| > M} w_k ≤ 1 / M^2`, quantitative bulk replacement bound, Lipschitz regularity of `x ↦ φ(x) e^{-x^2/2}`, and quantitative Riemann sum approximation on `[-M, M]`. |
| `Papers/arxiv_2605_25227/DistributionalLimit.lean` | Section 2, Section 3 & Appendix A Step 4: Gaussian tail estimate, master quantitative Schwartz-seminorm bound on `\|⟨T_n, φ⟩ - ⟨T_𝓝, φ⟩\|`, **Proposition (De Moivre--Laplace, distributional form)** (`deMoivre_laplace_distributional`), uniform convergence on von Neumann bounded subsets of `𝓢(ℝ, ℝ)` (`tendstoUniformlyOn_standardizedBinomialCLM_of_isVonNBounded`), convergence `T_n → T_𝓝` in the strong dual `𝓢(ℝ, ℝ) →L[ℝ] ℝ` (`tendsto_standardizedBinomialCLM`), in `𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ` (`tendsto_standardizedBinomialDist`), and in `𝓢'(ℝ, ℂ)` (`tendsto_standardizedBinomialTemperedDist`), De Moivre's interval indicator and symmetric `s`-`σ` convergence (`tendsto_intervalIndicatorProbe`, `tendsto_symmetricSigmaProbe`), convergence of weak moments and regularized characteristic functions, and concrete non-vacuity witnesses on a nonzero Schwartz function (`TauCeti.hermiteSchwartzMap 0`). |
| `Papers/arxiv_2605_25227.lean` | Top-level umbrella module exporting `Papers.arxiv_2605_25227`. |
