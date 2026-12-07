# Formalization of *"The aspect ratio of the Twin Dragon is $1/\varphi$"* (`arXiv:2604.05010`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint *"The aspect ratio of the Twin Dragon is $1/\varphi$"* by Dmitry Mekhontsev (`arXiv:2604.05010`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Dmitry Mekhontsev, *"The aspect ratio of the Twin Dragon is $1/\varphi$"*, `arXiv:2604.05010v5` (`twin-dragon-aspect-ratio.tex`, lines 1–1208).

All main theorems and calculations of `arXiv:2604.05010` hold as proved in the paper. During formalization, four minor boundary-case and sign/symmetry statement discrepancies were identified in Sections 3 and 4; each is documented below using the exact compiled environment numbers of `twin-dragon-aspect-ratio.tex` (where `theorem`, `corollary`, `proposition`, `lemma`, `example`, and `remark` share the `[theorem]` counter at lines 9–16) together with a compiling Lean counterexample on the paper's canonical carriers and the corresponding sharp characterization.

---

### 1. Principal-Branch Sign at the Boundary $\ell = 0$ in Proposition 12(ii)

- **Source location**: Section 3, Proposition 12(ii) (`twin-dragon-aspect-ratio.tex`, lines 644–645, 655–661) and Remark 13 (`twin-dragon-aspect-ratio.tex`, lines 770–781), `arXiv:2604.05010`.
- **Note**: Proposition 12 quantifies over integers $N \ge 2$ and $0 \le \ell < 2\sqrt{N}$, and Part (ii) states that the major-axis angle defined in Theorem 2 (Equation (3)) by $\psi = \frac{1}{2}\arg\omega$ satisfies
  $$\psi_{N,\ell} = -\frac{1}{2}\arg(\lambda^2 - 1),$$
  with Remark 13 (lines 777–778) adding that at $\ell = 0$ one has $\lambda^2 - 1 = -(N + 1)$ and $\psi = -\pi/2$. Under the standard principal argument $\arg : \mathbb{C}^\times \to (-\pi, \pi]$, when $\ell = 0$ ($\lambda_{N,0} = i\sqrt{N}$), both $\lambda^2 - 1 = -(N + 1)$ and $\omega = \sigma^2 / (\lambda^2 - 1) = -\sigma^2 / (N + 1)$ lie on the negative real axis, where $\arg(-(N + 1)) = +\pi$. Consequently, $\psi_{N,0} = \frac{1}{2}\arg(\omega) = +\pi/2$, whereas $-\frac{1}{2}\arg(\lambda^2 - 1) = -\pi/2$. Geometrically, $+\pi/2$ and $-\pi/2$ differ by $\pi$ and therefore span the exact same vertical principal axis of inertia, while as real numbers they have opposite signs along the branch cut.
- **Lean counterexample**: `Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_two_zero_ne` (`Papers/arxiv_2604_05010/LambdaFamily.lean`), proving at $(N, \ell) = (2, 0)$ that $\psi_{2,0} = \pi/2$, $-\frac{1}{2}\arg(\lambda_{2,0}^2 - 1) = -\pi/2$, and $\psi_{2,0} \ne -\frac{1}{2}\arg(\lambda_{2,0}^2 - 1)$.
- **Sharp amended statements**:
  - `Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos` and `Papers.arxiv_2604_05010.ifsMajorAxisAngle_quadTile_of_pos` (`Papers/arxiv_2604_05010/LambdaFamily.lean`): exact real equality $\psi_{N,\ell} = -\frac{1}{2}\arg(\lambda_{N,\ell}^2 - 1)$ for all $N \ge 2$ and $1 \le \ell$ ($\ell^2 < 4N$).
  - `Papers.arxiv_2604_05010.two_mul_quadTileMajorAxisAngle_coe_angle` and `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_quadTile_neg_arg_div_two` (`Papers/arxiv_2604_05010/LambdaFamily.lean`): unconditional congruence $2\psi_{N,\ell} \equiv -\arg(\lambda_{N,\ell}^2 - 1) \pmod{2\pi}$ in `Real.Angle` and unit principal-eigenvector property of $(\cos\theta, \sin\theta)$ at $\theta = -\frac{1}{2}\arg(\lambda_{N,\ell}^2 - 1)$ for all $N \ge 2$ and $\ell^2 < 4N$ (including $\ell = 0$).

---

### 2. Sign of $q = \mathrm{Im}(\lambda)$ and Associates of $1 + i$ in Proposition 14

- **Source location**: Section 4, Proposition 14 (`twin-dragon-aspect-ratio.tex`, lines 858–882), `arXiv:2604.05010`.
- **Note**: Proposition 14 lets $\lambda = p + qi \in \mathbb{Z}[i] \setminus \mathbb{R}$ with $|\lambda|^2 = N$ and $m \ge 1$ without restricting the signs of $p$ and $q$, and asserts:
  1. $\kappa_m^* \le 1 \iff m q \le N - 1$;
  2. in Part (a), equality $\kappa_1^* = 1$ holds only for $\lambda = 1 + i$;
  3. in Part (b), $\kappa_m^* = 1$ corresponds to $m = (N - 1)/q$.

  As Lemma 19 (`twin-dragon-aspect-ratio.tex`, lines 1053–1057) later writes explicitly for $\lambda \in \mathbb{C} \setminus \mathbb{R}$, the squared identity $|\lambda^2 - 1|^2 = (N - 1)^2 + 4 q^2$ yields $4 m^2 q^2 \le 4(N - 1)^2$, which is equivalent to $m |q| \le N - 1$ rather than $m q \le N - 1$. When $q < 0$ (for example $\lambda = 1 - i \in \mathbb{Z}[i] \setminus \mathbb{R}$ with $N = 2$ and $m = 2$), $m q = -2 \le 1 = N - 1$ holds trivially while $\kappa_2^*(1 - i) = \sqrt{5/2} > 1$. Likewise, in Part (a), $|q| = N - 1 = 1$ with $p^2 + q^2 = 2$ holds for all four associates $\lambda \in \{\pm 1 \pm i\}$ (including $\lambda = -1 + i$ even when $q > 0$ is imposed).
- **Lean counterexamples**:
  - `Papers.arxiv_2604_05010.prop_golden_neg_im_counterexample` (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`): for $\lambda = 1 - i$ (`⟨1, -1⟩ : GaussianInt`) and $m = 2$, $2 \cdot \mathrm{Im}(\lambda) \le \mathbf{N}(\lambda) - 1$ holds while $1 < \kappa_2^*(\lambda)$.
  - `Papers.arxiv_2604_05010.prop_golden_associate_eq_one_counterexample` (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`): $\lambda = -1 + i$ (`⟨-1, 1⟩ : GaussianInt`) satisfies $\mathrm{Im}(\lambda) > 0$, $\mathbf{N}(\lambda) \ge 2$, $\lambda \ne 1 + i$, and $\kappa_1^*(\lambda) = 1$.
- **Sharp amended statements** (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`):
  - `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff`: $\kappa_m^*(\lambda) \le 1 \iff m |\mathrm{Im}(\lambda)| \le \mathbf{N}(\lambda) - 1$ (and `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff_of_im_pos` under $\mathrm{Im}(\lambda) > 0$).
  - `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_iff`: $\kappa_1^*(\lambda) = 1 \iff \lambda \in \{1 + i, -1 + i, 1 - i, -1 - i\}$ (and `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_iff_firstQuadrant` characterizing $\lambda = 1 + i$ under $\mathrm{Re}(\lambda) \ge 0$ and $\mathrm{Im}(\lambda) > 0$).
  - `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_eq_one_iff` and `Papers.arxiv_2604_05010.measureAspectRatio_gaussianInt_collinear_eq_inv_metallicRatio`: collinear metallic-ratio identity with $m = (\mathbf{N}(\lambda) - 1) / |\mathrm{Im}(\lambda)|$.

---

### 3. Associates in $\mathbb{Z}[i]$ vs. Coordinate Sign/Conjugation Symmetry in Corollary 15

- **Source location**: Section 4, Corollary 15 (`twin-dragon-aspect-ratio.tex`, lines 912–918), `arXiv:2604.05010`.
- **Note**: Corollary 15 states that *"Up to associates, $\kappa_1^* = 1/2$ if and only if $\lambda \in \{2 + i, 2 + 3i, 1 + 4i\}$"*, and more generally classifies $\kappa_1^* = 1/m$ ($m \ge 1$) up to associates by $m = 1$ ($\lambda = 1 + i$) and $m = 2$ (those three Gaussian primes). In $\mathbb{Z}[i]$, the unit group is $\{\pm 1, \pm i\}$, and multiplication by $\pm i$ swaps $|p|$ and $|q|$, changing $|\lambda^2 - 1|^2 = (N - 1)^2 + 4 q^2$:
  - $\lambda = -1 + 2i = i(2 + i)$ is associated to $2 + i$ in $\mathbb{Z}[i]$, yet $\kappa_1^*(-1 + 2i) = \sqrt{2/5} \ne 1/2$ (consistent with row 3 of Table 2 at line 1018 for $\lambda = 1 + 2i$);
  - conversely, the complex conjugate $\lambda = 2 - i$ satisfies $\kappa_1^*(2 - i) = 1/2$, yet $2 - i$ is not associated in $\mathbb{Z}[i]$ to any of $2 + i$, $2 + 3i$, or $1 + 4i$.

  The quantity $\kappa_1^*(p + qi)$ is invariant under coordinate sign changes $(p, q) \mapsto (\pm p, \pm q)$ (negation and complex conjugation), rather than multiplication by $\pm i$.
- **Lean counterexamples** (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`):
  - `Papers.arxiv_2604_05010.cor_half_associated_not_invariant_counterexample`: `Associated (⟨2, 1⟩ : GaussianInt) ⟨-1, 2⟩`, yet $\kappa_1^*(-1 + 2i) = \sqrt{2/5} \ne 1/2$.
  - `Papers.arxiv_2604_05010.cor_half_conj_not_associated_counterexample`: $\kappa_1^*(2 - i) = 1/2$, while `⟨2, -1⟩ : GaussianInt` is not `Associated` to any element of $\{2 + i, 2 + 3i, 1 + 4i\}$.
- **Sharp amended statements** (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`):
  - `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff`: for non-real $\lambda \in \mathbb{Z}[i]$ with $\mathbf{N}(\lambda) \ge 2$ and $m \ge 1$, $\kappa_1^*(\lambda) = 1/m$ iff either $m = 1$ and $(|\mathrm{Re}(\lambda)|, |\mathrm{Im}(\lambda)|) = (1, 1)$ or $m = 2$ and $(|\mathrm{Re}(\lambda)|, |\mathrm{Im}(\lambda)|) \in \{(2, 1), (2, 3), (1, 4)\}$.
  - `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff` and `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff_posQuadrant`: exact classification of $\kappa_1^*(\lambda) = 1/2$ across all $\lambda \in \mathbb{Z}[i] \setminus \mathbb{R}$ and in the positive quadrant $\mathrm{Re}(\lambda) > 0$, $\mathrm{Im}(\lambda) > 0$.

---

### 4. Non-Real Base Hypothesis $\lambda \notin \mathbb{R}$ in Theorem 16(b)

- **Source location**: Section 4, Theorem 16(b) (`twin-dragon-aspect-ratio.tex`, lines 943–944 and proof line 968), `arXiv:2604.05010`.
- **Note**: Theorem 16(b) states that for every $m \ge 1$, *"Any such tile over $\mathbb{Z}[i]$ requires at least $\lceil\sqrt{m}\,\rceil^2 + 1$ maps."* The proof at line 968 begins by assuming $\lambda = p + qi \in \mathbb{Z}[i] \setminus \mathbb{R}$ ($q \ne 0$). If real Gaussian integers $\lambda \in \mathbb{Z} \subseteq \mathbb{Z}[i]$ are permitted together with two-dimensional complete residue systems in $\mathbb{Z}[i]$, then at $m = 4$ the real base $\lambda = 2 \in \mathbb{Z}[i]$ has norm $N = 4 < \lceil\sqrt{4}\,\rceil^2 + 1 = 5$. Choosing the 4-element digit set
  $$D = \{0,\; 1,\; 3i,\; 1 - i\} \subseteq \mathbb{Z}[i],$$
  whose elements represent the four residue classes of $\mathbb{Z}[i] / 2\mathbb{Z}[i]$, produces a genuine 4-map plane-filling self-similar tile over $\mathbb{Z}[i]$ satisfying the Open Set Condition with centered variance $\sigma^2 = 5/2$, algebraic variance $\tau = -2 - i$ ($|\tau| = \sqrt{5}$, so $\kappa = |\tau|/\sigma^2 = 2/\sqrt{5} = \kappa_4^*(2)$), and aspect ratio
  $$\mathrm{AR} = \frac{1}{\mu_4} = \sqrt{5} - 2 = \frac{1}{\varphi^3}$$
  using $4$ maps rather than $5$.
- **Lean counterexample**: `Papers.arxiv_2604_05010.realBaseTwo_metallicFour_counterexample` (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`), constructing the 4-map CRS `Papers.arxiv_2604_05010.realBaseTwoDigits` over `Papers.arxiv_2604_05010.gaussSubring` for $\lambda = 2$, proving that it tiles $\mathbb{C}$ by $\mathbb{Z}[i]$-translations, satisfies `Dynamics.SatisfiesOSC`, has positive Lebesgue area, achieves aspect ratio $(\mathrm{metallicRatio}\,4)^{-1}$, and has $4 < \lceil\sqrt{4}\,\rceil^2 + 1$ branches.
- **Sharp amended statements** (`Papers/arxiv_2604_05010/MetallicRatioTiles.lean`):
  - `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_norm_of_aspectRatio_eq_inv_metallicRatio` and `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_card_of_gaussSubring_crs`: prove $\lceil\sqrt{m}\,\rceil^2 + 1 \le N$ for every non-real Gaussian integer $\lambda \in \mathbb{Z}[i]$ (`lam.im ≠ 0`) admitting an IFS or $\mathbb{Z}[i]$-CRS tile with aspect ratio $1/\mu_m$.

---

### Typographical Observation in Figure 1 Caption

In the caption of Figure 1 (`twin-dragon-aspect-ratio.tex`, line 536), the major-axis angles of the Lévy C curve ($a = (1 - i)/2$, $s = (i, 1)$, $t = (-1, 1)$) and Heighway Dragon ($s = (-1, i)$, $t = (-1, 1)$) are parenthetically noted as $\psi = 0^\circ$ and $\psi \approx 18^\circ$. Under the unrotated digit conventions of Example 7 (lines 446–474), Equation (1) gives $\omega = a^2 \tau = -i/2$, so Equation (3) gives $\psi = \frac{1}{2}\arg(-i/2) = -\pi/4 = -45^\circ$ for both parameterizations in Example 7 (whereas Figure 1 plots rotated embeddings of the two curves). Because figure captions are illustrative rather than theorem statements, this is noted only for reader clarity.

## Source & Attribution

- **Title**: *The aspect ratio of the Twin Dragon is $1/\varphi$*
- **Author**: Dmitry Mekhontsev (Novosibirsk State University; ORCID: https://orcid.org/0009-0001-5065-7890)
- **Copyright**: Copyright © 2026 Dmitry Mekhontsev, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2604.05010 (`arXiv:2604.05010`; Zenodo DOI: https://doi.org/10.5281/zenodo.19440753)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2604_05010/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2604.05010` by translating and proving its mathematical definitions, theorems, propositions, corollaries, lemmas, examples, and remarks in Lean 4 (including explicit boundary-case refinements documented in `## Formalization Notes`). No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

All sections and mathematical results of `arXiv:2604.05010` are formalized on canonical complex-analytic, measure-theoretic, fractal-dynamical, and algebraic-number-theoretic carriers:

1. **Equal-contraction IFSs, invariant measures, and shape descriptors** (`Defs.lean`, `CovarianceDefs.lean`, `MomentFormula.lean`):
   - Orientation-preserving and orientation-reversing branches $f_k(z) = a(s_k z + t_k)$ and $f_k(z) = a(s_k \bar{z} + t_k)$ (`Papers.arxiv_2604_05010.simBranch`, `Papers.arxiv_2604_05010.simIFS`), Hutchinson compact attractor (`Papers.arxiv_2604_05010.ifsAttractor`), symbolic coding map (`Papers.arxiv_2604_05010.ifsCodingMap`), and unique invariant equal-weight probability measure (`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`, `Papers.arxiv_2604_05010.eq_ifsSelfSimilarMeasure_of_eq_sum_map`).
   - Planar $2 \times 2$ covariance matrix (`Papers.arxiv_2604_05010.complexCovMatrix`), eigenvalues (`Papers.arxiv_2604_05010.covMaxEigenval`, `Papers.arxiv_2604_05010.covMinEigenval`), geometric aspect ratio (`Papers.arxiv_2604_05010.measureAspectRatio`), centered $p \times q$ rectangle uniform-measure benchmark (`Papers.arxiv_2604_05010.measureAspectRatio_uniformRectMeasure`), and translation centering conjugacy (`Papers.arxiv_2604_05010.ifsCenteringShift`, Remark 1).
   - Closed-form complex second moment $\omega = E_\mu[Z^2]$ via Cramer's rule (`Papers.arxiv_2604_05010.ifsSecondMoment_eq`), covariance polar decomposition and unit principal-axis eigenvector (`Papers.arxiv_2604_05010.complexCovMatrix_ifsSelfSimilarMeasure_polar`, `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_ifsMajorAxisAngle`), ellipticity $\rho$ (`Papers.arxiv_2604_05010.ifsEllipticity`), aspect ratio $\mathrm{AR}^2 = (1 - \rho)/(1 + \rho)$ (`Papers.arxiv_2604_05010.sq_measureAspectRatio_ifsSelfSimilarMeasure`, Theorem 2 and Remark 11), trivial-rotation anisotropy formulas in $\kappa = |\tau|/\sigma^2 \in [0, 1]$ (`Papers.arxiv_2604_05010.sq_measureAspectRatio_of_rot_one`, Corollary 3), and the sharp collinear upper bound $\mathrm{AR} \le |a|$ with equality iff $\mathrm{Re}(a) = 0$ (Remark 10).

2. **Self-similar digit tiles, Open Set Condition, and Hausdorff/Lebesgue identification** (`DigitTile.lean`):
   - Identification of normalized two-dimensional Hausdorff measure $\mathcal{H}^2|_A / \mathcal{H}^2(A)$ with normalized planar Lebesgue measure (`Papers.arxiv_2604_05010.normalizedVolume_eq_normalizedHausdorffMeasure_two`) and Hutchinson's measure-zero overlap and self-similarity theorem at similarity dimension $2$ (`Papers.arxiv_2604_05010.volume_inter_image_eq_zero_of_selfSimilar`, `Papers.arxiv_2604_05010.normalizedVolume_eq_sum_map`).
   - Complete residue system (CRS) digit tiles over discrete cobounded subrings $L \subseteq \mathbb{C}$ (`Papers.arxiv_2604_05010.IsDiscreteSubringCRS`), proving full-plane lattice tiling $\bigcup_{q \in L}(K + q) = \mathbb{C}$, nonempty interior and positive Lebesgue area via the Baire category theorem (`Papers.arxiv_2604_05010.nonempty_interior_and_volume_pos_of_crs`), and Bandt's Open Set Condition (`Papers.arxiv_2604_05010.satisfiesOSC_digitTileIFS_of_crs`), instantiated on $\mathbb{Z}[\lambda_{N,\ell}]$ and $\mathbb{Z}[i]$.

3. **Imaginary quadratic contractions and real quadratic subfields** (`QuadraticField.lean`):
   - Norm-modulus bridge $|\varphi(\alpha)|^2 = \mathbf{N}_{K/\mathbb{Q}}(\alpha)$ for both `QuadraticAlgebra ℚ (-(D : ℚ)) 0` and any abstract imaginary quadratic number field (`[NumberField K] [NumberField.IsTotallyComplex K]`, `Module.finrank ℚ K = 2`).
   - Membership $\mathrm{AR}^2 \in \mathbb{Q}(\sqrt{d})$ (`IntermediateField.adjoin ℚ {√d}` and `Real.IsRatSqrt d`) for $d$ the square-free part of $\mathbf{N}(\lambda^2 - 1)$ when $\kappa = 1$ (Corollary 4) and for $d_r$ the square-free part of $\mathbf{N}(\lambda^2 - 1)/\kappa^2$ with $\kappa^2 \in \mathbb{Q}$ for arbitrary algebraic-integer digits $t_k \in \mathcal{O}_K$ (Corollary 9).

4. **Headline Twin Dragon theorem and rotational/reflective examples** (`TwinDragon.lean`, `TwinDragonExamples.lean`):
   - **Twin Dragon** (Example 5 and Remark 6): Open Set Condition (`Papers.arxiv_2604_05010.satisfiesOSC_twinDragonIFS`), positive area (`Papers.arxiv_2604_05010.volume_twinDragonAttractor_pos`), coincidence of `Papers.arxiv_2604_05010.twinDragonMeasure` with normalized Lebesgue and $\mathcal{H}^2$ measure on `Papers.arxiv_2604_05010.twinDragonAttractor` (`Papers.arxiv_2604_05010.twinDragonMeasure_eq_normalizedHausdorffMeasure_two`), covariance matrix $\frac{1}{5}\begin{pmatrix}2 & -1 \\ -1 & 3\end{pmatrix}$ (`Papers.arxiv_2604_05010.complexCovMatrix_twinDragonMeasure`), eigenvalues $\frac{1}{2}(1 \mp 1/\sqrt{5})$, aspect ratio $\mathrm{AR} = 1/\varphi$ (`Papers.arxiv_2604_05010.measureAspectRatio_twinDragonMeasure`, `Papers.arxiv_2604_05010.measureAspectRatio_normalizedHausdorff_twinDragonAttractor`), and major-axis angle $\psi = -\arctan\varphi$ with $\tan\psi = -\varphi$ (`Papers.arxiv_2604_05010.twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio`, `Papers.arxiv_2604_05010.tan_twinDragonMajorAxisAngle`).
   - **Table 1** ($\lambda = 1 + i, 2 + i, 1 + 2i$), **Example 7** (orthogonal two-map condition $u = 0 \iff s_1/s_0 = \pm i$, Lévy C curve and Heighway Dragon $\mathrm{AR} = 1/\sqrt{3}$), and **Example 8** (orientation-reversing conjugate parallelogram $\mathrm{AR} = 1/\varphi^2$ with attractor $\mathrm{convexHull}_{\mathbb{R}}\{\pm i, \pm(2 - i)\}$).

5. **The $\lambda_{N,\ell}$ two-parameter tile family** (`LambdaFamily.lean`, `LambdaFamilyExamples.lean`):
   - Section 3, Proposition 12, and Remark 13: $N$-map centered standard-digit CRS tiles for $x^2 - \ell x + N = 0$ ($N \ge 2$, $\ell^2 < 4N$), closed-form aspect ratio (`Papers.arxiv_2604_05010.measureAspectRatio_quadTileMeasure`) and orientation (`Papers.arxiv_2604_05010.quadTileMajorAxisAngle_of_pos`, `Papers.arxiv_2604_05010.two_mul_quadTileMajorAxisAngle_coe_angle`), the $\ell = 2$ sub-family and metallic tangent law $\tan\psi = -\mu_m$ (`Papers.arxiv_2604_05010.tan_ifsMajorAxisAngle_quadTile_sq_add_one`), selected table values, limits as $N \to \infty$ and $\ell \to 2\sqrt{N}$, maximum $1/\sqrt{N}$ at $\ell = 0$, the explicit rectangle attractor $[-1, 1] \times [-\sqrt{2}, \sqrt{2}]$ and its translation tiling (`Papers.arxiv_2604_05010.iUnion_translate_rect_two_zero_eq_univ`), and the tame twindragon $\mathrm{AR}^2 = (9 - 4\sqrt{2})/7$.

6. **Metallic-ratio tiles over $\mathbb{Z}[i]$ and uniqueness of $\mathbb{Z}[i]$** (`MetallicRatioTiles.lean`, `QuadraticRingUniqueness.lean`, and `PaperLib/NumberTheory/Real/MetallicRatio.lean`):
   - Section 4: reusable metallic-ratio foundations (`Real.metallicRatio` in `PaperLib.NumberTheory.Real.MetallicRatio`), the 5-map $\lambda = 2 + i$ golden-ratio tile (`Papers.arxiv_2604_05010.fiveMapTwoAddI_tile_aspectRatio`), target anisotropy $\kappa_m^*(\lambda)$ (`Papers.arxiv_2604_05010.metallicTargetAnisotropy`, Proposition 14 and Lemma 19), classification of $\kappa_1^* = 1/m$ and $\kappa_1^* = 1/2$ (`Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff`, Corollary 15), realization of every reciprocal metallic ratio $1/\mu_m$ by a plane-filling self-similar tile over $\mathbb{Z}[i]$ together with the non-real map-count lower bound $\lceil\sqrt{m}\,\rceil^2 + 1$ and square-index sharpness (Theorem 16), small admissible non-real Gaussian norms (`Papers.arxiv_2604_05010.exists_gaussianInt_im_ne_zero_norm_eq_iff_le_thirteen`, Remark 17), all rows of Table 2 plus the 17-map $\lambda = 1 + 4i$ golden-ratio CRS tile existence theorem (`Papers.arxiv_2604_05010.tableTwoOneAddFourI_tile_aspectRatio`, `Papers.arxiv_2604_05010.exists_oneAddFourI_crs_tile_goldenRatio`, Remark 18), and uniqueness of $\mathbb{Z}[i]$ among imaginary quadratic rings of integers admitting collinear metallic-ratio tiles (`Papers.arxiv_2604_05010.exists_collinear_crsTile_imaginaryQuadratic_iff`, Corollary 20).

## Module Overview

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_05010/Defs.lean` | Section 1–2 IFS branches, attractors, coding maps, and invariant measures |
| `Papers/arxiv_2604_05010/CovarianceDefs.lean` | Covariance matrix, eigenvalues, aspect ratio, digit statistics, and Remark 1 |
| `Papers/arxiv_2604_05010/DigitTile.lean` | Planar $\mathcal{H}^2$/Lebesgue bridge, Hutchinson dimension-2 overlap theorem, and Bandt / Lagarias–Wang CRS digit tiles |
| `Papers/arxiv_2604_05010/MomentFormula.lean` | Section 2 Theorem 2, Corollary 3, Remark 10, and Remark 11 |
| `Papers/arxiv_2604_05010/QuadraticField.lean` | Section 2 Corollary 4 and Corollary 9 on imaginary quadratic contractions and digits |
| `Papers/arxiv_2604_05010/TwinDragon.lean` | Section 2 Example 5 ($\mathrm{AR} = 1/\varphi$) and Remark 6 |
| `Papers/arxiv_2604_05010/TwinDragonExamples.lean` | Section 2 Table 1, Example 7, and Example 8 |
| `Papers/arxiv_2604_05010/LambdaFamily.lean` | Section 3 Proposition 12 and $\ell = 2$ metallic orientations |
| `Papers/arxiv_2604_05010/LambdaFamilyExamples.lean` | Section 3 Remark 13, selected values, limits, rectangle tile/tiling, and tame twindragon |
| `Papers/arxiv_2604_05010/MetallicRatioTiles.lean` | Section 4 5-map $2 + i$ tile, Proposition 14, Corollary 15, Theorem 16, Remark 17, Table 2, Remark 18 ($\lambda = 1 + 4i$), and Lemma 19 |
| `Papers/arxiv_2604_05010/QuadraticRingUniqueness.lean` | Section 4 Corollary 20 on uniqueness of $\mathbb{Z}[i]$ |
| `## Formalization Notes` | Four boundary/sign statement notes in Sections 3–4 with compiling Lean counterexamples and amended statements |

## Verification

From the repository root:

```bash
lake build --no-ansi -q Papers_arxiv_2604_05010
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root . README.md formalization.yaml Papers/arxiv_2604_05010
```
