# Direct Reconstruction for Acoustic Inverse Born Scattering (`arXiv:2606.05977v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, theorems,
regularization identities, and analytical examples in **Direct reconstruction for acoustic inverse
Born scattering** by **Nuutti Hyvönen** and **Lisa Schätzle** (`arXiv:2606.05977v2`).

## Formalization Notes

Source: Nuutti Hyvönen and Lisa Schätzle, *"Direct reconstruction for acoustic inverse Born
scattering"*, `arXiv:2606.05977v2` (`inverse_Born_scattering_revision.tex`).

All main results of Sections 1–3 (including Proposition 1.1, Remark 2.1, Proposition 2.2,
Definition 2.3, Theorem 2.4, Example 2.5, Example 2.6, and Remark 3.1) hold as stated. One
typographical discrepancy in a displayed formula in Section 4 is recorded below together with its
formalized counterexample and amended identity.

### 1. Section 4, Example 4.1: Analytical Born Far-Field Series for the Three-Disc Contrast

- **Compiled source statement (`arXiv:2606.05977v2`, Section 4, Example 4.1)**:
  For the piecewise constant three-disc contrast
  $$q = \chi_{B_{r_1}(c_1)} - 0.25 \chi_{B_{r_2}(c_2)} + 0.5 \chi_{B_{r_3}(c_3)}$$
  enclosed in $B_1(0)$ with $c_1 = (-0.35, 0.4)^\top$, $c_2 = (-0.1, -0.45)^\top$,
  $c_3 = (0.45, 0.1)^\top$, $r_1 = r_2 = 0.3$, and $r_3 = 0.2$, the displayed formula writes the Born
  far-field pattern at equiangular directions $\widehat{x}_m, d_n \in S^1$ as
  $$u_B^\infty(\widehat{x}_m, d_n) = \sum_{i=1}^3 \sum_{l=1}^\infty 2\pi^2 (\kappa r_i)^2 \bigl(J_{l-1}^2(\kappa r_i) - J_{l-2}(\kappa r_i) J_l(\kappa r_i)\bigr) \mathbf{e}_l^{c_i}(\widehat{x}_m - d_n).$$

- **Discrepancy with Eq. `(1.5)`**:
  Comparing the displayed series with the integral definition
  $u_B^\infty(\widehat{x}, d) = \kappa^2 \int_{B_1(0)} q(y) e^{-i \kappa (\widehat{x} - d) \cdot y} \, dy$
  and the single-disc Lommel–Bessel coefficients from Example 2.5
  shows three typographical omissions in the displayed expression:
  1. The inclusion weights $(w_1, w_2, w_3) = (1, -0.25, 0.5)$ multiplying
     $\chi_{B_{r_i}(c_i)}$ in $q$ are omitted from the sum over $i \in \{1, 2, 3\}$.
  2. The summation index $l \ge 1$ covers only nonnegative Bessel orders $m = l - 1 \ge 0$ (and
     shifts the angular harmonic index from $m$ to $l = m + 1$) instead of summing over all integer
     angular frequencies $m \in \mathbb{Z}$.
  3. The angular factor is written as $\mathbf{e}_l^{c_i}(\widehat{x}_m - d_n)$ at the difference
     vector $\widehat{x}_m - d_n$ rather than the rank-one Hilbert–Schmidt basis kernel
     $\mathbf{e}_m^{c_i}(\widehat{x}_m) \overline{\mathbf{e}_m^{c_i}(d_n)}$.

- **Formalized counterexample (`Papers/arxiv_2606_05977/SamplingExamples.lean`)**:
  - `Papers.arxiv_2606_05977.threeDiscs_subset_unitBall` and
    `Papers.arxiv_2606_05977.threeDiscs_pairwise_disjoint` verify that the three open discs lie
    strictly inside $B_1(0)$ and are pairwise disjoint.
  - `Papers.arxiv_2606_05977.summable_threeDiscsSourceFormula_term` proves that the literal
    displayed series (`Papers.arxiv_2606_05977.threeDiscsSourceFormula`) is absolutely summable
    for every inclusion $i$, wavenumber $\kappa$, and pair of directions, and
    `Papers.arxiv_2606_05977.equiangularDir_62_sub_63_ne_zero` verifies that at the Example 4.1
    grid parameter $L = 125$ the adjacent equiangular directions at `Fin` indices `62` and `63`
    have a nonzero difference vector (so no origin convention for $\arg$ is involved).
  - `Papers.arxiv_2606_05977.threeDiscs_sourceFormula_ne_bornFarFieldPattern` proves under
    standard Lean axioms that at the Example 4.1 parameters $\kappa = 30$ and $L = 125$, the real
    part of `threeDiscsSourceFormula` at indices `(62, 63)` exceeds $450$, whereas the norm of the
    true `bornFarFieldPattern` of `threeDiscsContrast` is strictly less than $380$, establishing
    that the two values are unequal.

- **Amended analytical expansion (`Papers/arxiv_2606_05977/SamplingExamples.lean`)**:
  `Papers.arxiv_2606_05977.threeDiscs_bornFarFieldPattern_eq` proves for all $\kappa \in \mathbb{R}$
  and $\widehat{x}, d \in S^1$ the exact identity
  $$u_B^\infty(\widehat{x}, d) = \sum_{i=1}^3 w_i \sum_{m \in \mathbb{Z}} 2\pi^2 (\kappa r_i)^2 \bigl(J_m^2(\kappa r_i) - J_{m-1}(\kappa r_i) J_{m+1}(\kappa r_i)\bigr) \mathbf{e}_m^{c_i}(\widehat{x}) \overline{\mathbf{e}_m^{c_i}(d)}.$$

## Source & Attribution

- **Title**: *Direct reconstruction for acoustic inverse Born scattering*
- **Author(s)**: Nuutti Hyvönen, Lisa Schätzle (Department of Mathematics and System Analysis, Aalto University)
- **Copyright**: Copyright © 2026 Nuutti Hyvönen, Lisa Schätzle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05977 (`arXiv:2606.05977v2`, submitted 2026-10-05, updated 2026-10-06; `arXiv math.NA (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2606.05977v2`. Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4, including a repaired analytical far-field expansion for Example 4.1 documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem in `Papers.arxiv_2606_05977` and its supporting `PaperLib.Analysis.Fourier`
modules is proved purely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms and zero conditional conjecture hypotheses.

The formalization covers Sections 1–4 of `arXiv:2606.05977v2`:

- **Section 1 (`BornForward.lean`)**: incident plane waves $u^i(x, d) = e^{i \kappa x \cdot d}$ solving the homogeneous two-dimensional Helmholtz equation $(\Delta + \kappa^2) u^i = 0$ (Eq. `1.1a`), the Born far-field pattern $u_B^\infty(\widehat{x}, d)$ and far-field integral operator $F_B : L^2(S^1) \to L^2(S^1)$ (Eqs. `1.5`–`1.6`), reciprocity $u_B^\infty(\widehat{x}, d) = u_B^\infty(-d, -\widehat{x})$, Hilbert–Schmidt boundedness $\|T_B\|_{\mathscr{L}(L^2(\Omega), \mathrm{HS}(L^2(S^1)))} \le 2\pi \kappa^2 \sqrt{|\Omega|}$ (Proposition 1.1), the Ewald frequency disk $\{ \kappa(\widehat{x} - d) : \widehat{x}, d \in S^1 \} = \overline{B}_{2\kappa}(0)$, and injectivity of $T_B$ on bounded measurable domains $\Omega \subset \mathbb{R}^2$ via compact-support Fourier analyticity.
- **Section 2.1 (`BornDataMatrix.lean`, `Reconstruction.lean`)**: isometric contrast rescaling $L^2(B_R(c)) \simeq L^2(B_1(0))$, the modulated circle Fourier expansion coefficients $a_{m, n} = \langle F_B \mathbf{e}_n^c, \mathbf{e}_m^c \rangle_{L^2(S^1)}$ and their Jacobi–Anger integral representations (Eqs. `2.1`–`2.2`), separated polar bases $\Psi_{j, k}(y) = \mathbf{e}_j(\widehat{y}) R_k^{|j|}(|y|)$ characterized via weighted radial $L^2_r(0, 1)$ bases (Eqs. `2.3`–`2.4`), the infinite system-matrix relation $a_{m, n} = \sum_{j \in \mathbb{Z}} \sum_{k = 0}^\infty b_{m, n}^{j, k} c_{j, k}$ (Eqs. `2.5`–`2.6`), angular decoupling along the $(-j)$-th diagonal (Remark 2.1(i), Eq. `2.7`), and reciprocity symmetry $a_{-(m - j), -m} = (-1)^j a_{m, m - j}$ with noise-filtered averages $\widetilde{a}_{m, m - j}$ (Remark 2.1(ii), Eqs. `2.8`–`2.10`).
- **Sections 2.2–2.3 (`RadialGramSchmidt.lean`, `Reconstruction.lean`)**: radial Bessel-product functions $P_m^j(r) = J_m(\kappa R r) J_{m - j}(\kappa R r)$, index-reflection symmetry $P_{m - j}^{-j} = P_m^j$, linear independence and dense linear span of $(P_m^j)_{m \in \mathbb{Z}_{\ge j/2}}$ in $L^2_r(0, 1)$ (Proposition 2.2), Gram–Schmidt radial basis construction $(R_k^{|j|})_{k \in \mathbb{N}_0}$ (Definition 2.3, Eq. `2.18`), lower-triangular vanishing of $b_{m, m - j}^{j, k}$ for $k > m - \lceil j/2 \rceil$ (Eqs. `2.19`–`2.21`), infinite triangular systems $F^j c^j = a^j$ (Eqs. `2.22`–`2.24`), the exact recursive forward-substitution reconstruction formula for $c_{j, k}$ and full $L^2(B_R(c))$ contrast recovery (Theorem 2.4, Eq. `2.25`), and the concentric-disk indicator benchmark $q = \chi_{B_r(0)}$ via Lommel's Bessel integral identity (Example 2.5).
- **Example 2.6 & Section 3 (`Regularization.lean`)**: continuous real-valued pointwise representatives of $\widetilde{R}_k^{|j|}$ and $R_k^{|j|}$, the $(N + 1)^2$ mode count ($16$ for $N = 3$) and $(2N + 1) \times (2N + 1)$ central submatrix sufficiency (Example 2.6), diagonal truncation characterization under $a_{m, n} = 0$ for $|m|, |n| > N$ (Eq. `3.1`), unique solvability and determinant formulas for the $4N + 1$ finite lower-triangular systems $F^{j, N} c^{j, N} = a^{j, N}$ of size $N + 1 - \lceil |j|/2 \rceil$ (Eq. `3.2`), the quadrature Gram–Schmidt orthonormalization mean error $\varepsilon_{\mathrm{GSO}}$ (Remark 3.1, Eq. `3.3`), the assembled $(N + 1)(2N + 1) \times (N + 1)(2N + 1)$ block-diagonal system $F^N c^N = a^N$ with normal-matrix block decoupling $(F^N)^* F^N$ (Eq. `3.4`), and $L^2(B_R(c))$ convergence of the truncated contrast reconstruction to $q$ as $N \to \infty$.
- **Section 4 (`SamplingExamples.lean`)**: $2L \times 2L$ equiangular Born observation and center-modulated measurement matrices (Eqs. `4.1`–`4.2`), convergence of the 2D discrete Fourier quadrature coefficients to $a_{m, n}$ as $L \to \infty$, analytical Lommel–Bessel far-field series for shifted discoidal inclusions, and the three-disc piecewise constant contrast benchmark (Example 4.1).

Introductory background motivation on nonlinear inhomogeneous Helmholtz scattering (Lippmann–Schwinger integral equation and Sommerfeld radiation asymptotics in Section 1 prior to Subsection 1.1) and empirical MATLAB plots, random-noise Morozov discrepancy experiments, and numerical comparisons against prolate low-rank and NUFFT solvers in Section 4 (Examples 4.1–4.3 figures) are non-theorem prose and numerical experiments outside the theorem formalization.

## Module Map

### Paper Modules (`Papers/arxiv_2606_05977/`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_05977.lean` | Top-level umbrella exporting all `Papers.arxiv_2606_05977` modules |
| `Papers/arxiv_2606_05977/BornForward.lean` | Incident plane waves, Helmholtz PDE, Born far-field operator, Proposition 1.1 boundedness, Ewald disk, and Paley–Wiener inverse Born uniqueness |
| `Papers/arxiv_2606_05977/BornDataMatrix.lean` | Disk contrast affine rescaling, modulated Fourier data matrix $a_{m, n}$, Jacobi–Anger integral formulas, reciprocity symmetry, and noise-filtering averages |
| `Papers/arxiv_2606_05977/RadialGramSchmidt.lean` | Radial Bessel products $P_m^j$, linear independence, Gram–Schmidt radial basis $R_k^{|j|}$, system matrix $b_{m, n}^{j, k}$, and triangular forward-substitution solver |
| `Papers/arxiv_2606_05977/Reconstruction.lean` | Proposition 2.2 span density, unit-disk polar Hilbert basis $\Psi_{j, k}$, Remark 2.1 decoupling, Theorem 2.4 reconstruction recursion, and Example 2.5 analytic disc |
| `Papers/arxiv_2606_05977/Regularization.lean` | Example 2.6 mode count, Section 3 truncated and block-diagonal systems, Remark 3.1 quadrature Gram–Schmidt error, and $L^2(B_R(c))$ truncation convergence |
| `Papers/arxiv_2606_05977/SamplingExamples.lean` | Equiangular sampling matrices, 2D DFT quadrature convergence, shifted-disc far-field series, and Example 4.1 three-disc benchmark |

### Reusable Fourier & Bessel Prerequisites (`PaperLib/Analysis/Fourier/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Analysis/Fourier/CircleFourier.lean` | Unit-circle arc-length measure, standard and center-modulated circle Fourier Hilbert bases on $L^2(S^1)$ |
| `PaperLib/Analysis/Fourier/PolarDiskBasis.lean` | Weighted radial measure $r \, dr$ on $(0, 1)$, polar Fubini integration on $B_1(0)$, and separated polar Hilbert bases on $L^2(B_1(0))$ |
| `PaperLib/Analysis/Fourier/LommelIntegral.lean` | Lommel's radial integral for $J_n^2$, two-dimensional Jacobi–Anger difference expansion, and germ linear independence of Bessel products |
| `PaperLib/Analysis/Fourier/OpenBallUniqueness.lean` | Compact-support Paley–Wiener real-analyticity and $L^2(\Omega)$ uniqueness from open-ball Fourier vanishing |

## Formalization Notes Note

See `## Formalization Notes` for a collegial note on the displayed analytical series in
Section 4, Example 4.1 (`threeDiscs_sourceFormula_ne_bornFarFieldPattern` and the repaired expansion
`threeDiscs_bornFarFieldPattern_eq` in `Papers/arxiv_2606_05977/SamplingExamples.lean`).
