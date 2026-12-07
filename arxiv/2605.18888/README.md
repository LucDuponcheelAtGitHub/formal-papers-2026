# Spectral Geometric Mean and Trace Characterizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Airat Bikchentaev, Trung Hoa Dinh, Anh Vu Le, and Mohammad Sal Moslehian**, *Spectral geometric mean and trace characterizations* (`arXiv:2605.18888v1`, May 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Commuting Matrix Choice in the Section 3.2 Counterexample (`arXiv:2605.18888v1`, Section 3.2, lines 578–586)

- **Source location**: `Dinh-Le-Moslehian-Bikchentaev_POS-revision1-final__1_.tex` (`arXiv:2605.18888v1`), Section 3.2, lines 578–586.
- **Note**: To illustrate that the inequality
  $$\varphi(A \natural B) \le \varphi\!\left(\frac{A + B}{2}\right)$$
  can fail for a general positive linear functional $\varphi(X) = \mathrm{Tr}(SX)$, the text proposes
  $$A = \begin{pmatrix} 4 & 0 \\ 0 & 1 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \qquad S = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}.$$
  Because $A$ and $B$ commute, $A \natural B = A \# B = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix} \le \begin{pmatrix} 5/2 & 0 \\ 0 & 1 \end{pmatrix} = \frac{A + B}{2}$ in the Loewner order, so
  $$\varphi(A \natural B) = 1 \cdot 2 + 2 \cdot 1 = 4 \le \frac{9}{2} = 1 \cdot \frac{5}{2} + 2 \cdot 1 = \varphi\!\left(\frac{A + B}{2}\right).$$
  More generally, whenever $A, B \in \mathbb{P}_n$ commute, $A \natural B = A \# B \le \frac{A + B}{2}$ implies $\varphi(A \natural B) \le \varphi((A + B)/2)$ for every positive linear functional $\varphi$.
- **Lean verification of the source example**:
  - `Papers.arxiv_2605_18888.section3_2_paper_matrices_satisfy_inequality` in [SpectralMeanTrace.lean](Papers/arxiv_2605_18888/SpectralMeanTrace.lean#L902) proves $\mathrm{Tr}(S(A \natural B)) = 4 \le 9/2 = \mathrm{Tr}(S((A + B)/2))$ for the matrices above.
  - `Papers.arxiv_2605_18888.commute_spectralGeometricMean_le_midpoint` in [SpectralMeanTrace.lean](Papers/arxiv_2605_18888/SpectralMeanTrace.lean#L944) proves $\mathrm{Re}\,\varphi(A \natural B) \le \mathrm{Re}\,\varphi((A + B)/2)$ for all positive linear functionals $\varphi$ and all commuting $A, B \in \mathbb{P}_n$.
- **Amended counterexample**: Taking non-commuting $A, B \in \mathbb{P}_2$ resolves the example while preserving the intended claim that $\varphi(A \natural B) \le \varphi((A + B)/2)$ fails for non-tracial positive linear functionals. With
  $$S = \begin{pmatrix} 100 & 0 \\ 0 & 1 \end{pmatrix}, \quad A = \begin{pmatrix} 1 & 0 \\ 0 & 100 \end{pmatrix}, \quad X^{1/2} = \frac{1}{5}\begin{pmatrix} 3 & 2 \\ 2 & 3 \end{pmatrix}, \quad X = X^{1/2} X^{1/2}, \quad B = X A X,$$
  we have $A \natural B = X^{1/2} A X^{1/2} = \frac{1}{25}\begin{pmatrix} 409 & 606 \\ 606 & 904 \end{pmatrix}$ and
  $$\varphi\!\left(\frac{A + B}{2}\right) = \frac{799472}{625} < \frac{41804}{25} = \varphi(A \natural B),$$
  proved in `Papers.arxiv_2605_18888.exists_counterexample_spectralGeometricMean_gt_midpoint` in [SpectralMeanTrace.lean](Papers/arxiv_2605_18888/SpectralMeanTrace.lean#L967).

## Source & Attribution

- **Title**: *Spectral geometric mean and trace characterizations*
- **Author(s)**: Airat Bikchentaev, Trung Hoa Dinh, Anh Vu Le, Mohammad Sal Moslehian
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.18888 (`arXiv:2605.18888v1`); arXiv quant-ph (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, and examples across Sections 1–4 of `arXiv:2605.18888v1` on finite-dimensional complex matrix algebras $\mathbb{M}_n(\mathbb{C})$ (`Matrix n n ℂ`), under standard Lean axioms:

- **Sections 1–2 (`Preliminaries.lean`)**:
  - The Fiedler–Pták spectral geometric mean $A \natural B = (A^{-1} \# B)^{1/2} A (A^{-1} \# B)^{1/2}$, its characterization via $X A X = B$, positive definiteness on $\mathbb{P}_n$, positive homogeneity, unitary conjugation equivariance, and coincidence with the Kubo–Ando geometric mean $A \# B$ if and only if $AB = BA$.
  - Riesz representation of linear and positive linear functionals $\varphi(X) = \mathrm{Tr}(SX)$ with unique $S \ge 0$.
  - **Proposition 2.1**: Equivalence of traciality, unitary invariance, and constancy on rank-one projections, together with $\varphi = \alpha\,\mathrm{Tr}$ and rank-projection scaling.
- **Section 3.1 (`RankOnePerturbation.lean`)**:
  - The rank-one perturbation witness $F(\theta, \Delta)$ and explicit operator square roots of rank-one regularizations $\varepsilon I + t |u\rangle\langle u|$.
  - **Proposition 3.1**: For any positive linear functional $\varphi(X) = \mathrm{Tr}(SX)$ with $S \in \mathbb{P}_n$ non-scalar, there exist $A, B \in \mathbb{P}_n$ with $\varphi((A^{1/2} B A^{1/2})^{1/2}) > \frac{\varphi(A) + \varphi(B)}{2}$.
- **Section 3.2 (`SpectralMeanTrace.lean`)**:
  - Hilbert–Schmidt Cauchy–Schwarz inequality $\mathrm{Re}\,\mathrm{Tr}(A \natural B) \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(A)\,\mathrm{Re}\,\mathrm{Tr}(B)}$.
  - **Theorem 3.2**: Characterization $\varphi = c\,\mathrm{Tr}$ ($c \ge 0$) via $\varphi(A \natural B) \le \sqrt{\varphi(A)\,\varphi(B)}$ for all $A, B \in \mathbb{P}_n$.
  - **Theorem 3.3**: Characterization $\varphi = c\,\mathrm{Tr}$ ($c \ge 0$) via $\varphi((A \natural B)^2) \le \sqrt{\varphi(A^2)\,\varphi(B^2)}$ for all $A, B \in \mathbb{P}_n$.
  - Verification that the commuting diagonal example in Section 3.2 satisfies $\varphi(A \natural B) \le \varphi((A + B)/2)$ (and that this holds whenever $A, B \in \mathbb{P}_n$ commute), together with a genuine non-commuting $2 \times 2$ counterexample; see `## Formalization Notes`.
  - **Theorem 3.5**: Characterization $\varphi = c\,\mathrm{Tr}$ ($c \ge 0$) via $\varphi(A \natural B) \le \varphi((A + B)/2)$ for all $A, B \in \mathbb{P}_n$.
- **Section 4 (`QuantumFidelityTrace.lean`)**:
  - Density matrices ($\rho \ge 0$, $\mathrm{Tr}\,\rho = 1$), fidelity amplitude $\mathcal{F}(\rho, \sigma) = \mathrm{Re}\,\mathrm{Tr}\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$, Uhlmann fidelity $F(\rho, \sigma) = \mathcal{F}(\rho, \sigma)^2$, and the overlap–fidelity inequality $\mathrm{Re}\,\mathrm{Tr}(\rho \sigma) \le F(\rho, \sigma)$.
  - **Proposition 4.1**: No density matrix $S$ ($\mathrm{Tr}\,S = 1$) in dimension $n \ge 2$ satisfies $\mathrm{Re}\,\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\,\mathrm{Tr}(S Y))^2$ for all $Y \in \mathbb{P}_n$.
  - **Remark 4.2**: In $\mathbb{M}_2(\mathbb{C})$, $S = \mathrm{diag}(s, 1)$ with $s \ge 1$ satisfies $\mathrm{Re}\,\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\,\mathrm{Tr}(S Y))^2$ for all $Y \ge 0$.
  - **Proposition 4.3**: For $S \in \mathbb{P}_n$ with $\mathrm{Tr}\,S = n$ (including $n \ge 2$), $\mathrm{Re}\,\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\,\mathrm{Tr}(S Y))^2$ holds for all $Y \in \mathbb{P}_n$ if and only if $S = I$.

## Module Map

| Source Section | Lean Module | Key Declarations (`namespace Papers.arxiv_2605_18888`) |
|:--- |:--- |:--- |
| Sections 1–2 (Prop. 2.1) | [Preliminaries.lean](Papers/arxiv_2605_18888/Preliminaries.lean) | `spectralGeometricMean`, `PosDef.spectralGeometricMean_eq_geometricMean_iff_commute`, `isPositiveLinearFunctional_iff_exists_posSemidef`, `tracial_tfae`, `tracial_eq_smul_trace` |
| Section 3.1 (Prop. 3.1) | [RankOnePerturbation.lean](Papers/arxiv_2605_18888/RankOnePerturbation.lean) | `rankOnePerturbationWitness`, `cfcSqrt_smul_one_add_smul_ketBra`, `exists_posDef_gt_half_add_of_not_scalar` |
| Section 3.2 (Thms. 3.2, 3.3, 3.5) | [SpectralMeanTrace.lean](Papers/arxiv_2605_18888/SpectralMeanTrace.lean) | `re_trace_spectralGeometricMean_le`, `eq_smul_trace_of_spectralGeometricMean_le_sqrt_mul`, `spectralGeometricMean_sq_le_iff`, `exists_counterexample_spectralGeometricMean_gt_midpoint`, `eq_smul_trace_of_spectralGeometricMean_le_midpoint` |
| Section 4 (Props. 4.1 & 4.3, Rem. 4.2) | [QuantumFidelityTrace.lean](Papers/arxiv_2605_18888/QuantumFidelityTrace.lean) | `isDensityMatrix_ketBra` (on `Matrix.IsDensityMatrix`), `fidelityAmplitude`, `uhlmannFidelity`, `re_trace_mul_le_uhlmannFidelity`, `not_exists_densityMatrix_trace_mul_sq_le`, `diag_ge_one_trace_mul_sq_le`, `eq_one_iff_trace_mul_sq_le_of_trace_eq_card` |
