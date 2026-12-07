# Power-law asymptotics of fractional $L^p$ polar projection bodies (`arXiv:2601.05153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies* (`arXiv:2601.05153v1`), built on canonical star-body, dual-mixed-volume, Schwarz-symmetrization, and Sobolev space infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*, `arXiv:2601.05153v1` (`Tri_2025_PowerLaw_ProjectionBodies.tex`).

### Statement Discrepancies Under Standing Assumptions

#### 1. Missing $1 / (p(1 - s))$ Factor in Remark 3.2 (p. 7, lines 461–467)

- **Compiled statement (`arXiv:2601.05153v1`, Remark 3.2, p. 7)**: In Section 3, Remark 3.2 writes
  $$\int_{\mathbb{R}^n} \int_{\mathbb{R}^n} \frac{|f(x) - f(y)|^p}{\|x - y\|_K^{n + ps}} \, dx \, dy = \int_{\mathbb{S}^{n-1}} \rho_K(\xi)^{n + ps} \rho_{\Pi^{*,s}_p f}(\xi)^{-ps} \, d\xi = \frac{n}{p(1 - s)} \widetilde{V}_{-ps}(K, \Pi^{*,s}_p f).$$
- **Issue**: By the paper's normalization $\widetilde{V}_q(K, L) = \frac{1}{n} \int_{\mathbb{S}^{n-1}} \rho_K(\xi)^{n-q} \rho_L(\xi)^q \, d\xi$ (equation (2.2), p. 5), at $q = -ps$ the right-hand side equals $\frac{1}{p(1 - s)} \int_{\mathbb{S}^{n-1}} \rho_K(\xi)^{n+ps} \rho_{\Pi^{*,s}_p f}(\xi)^{-ps} \, d\xi$. Omitting the factor $1 / (p(1 - s))$ on the middle spherical integral makes the unscaled middle expression strictly differ from both outer expressions whenever $p(1 - s) \ne 1$ and the dual mixed volume is nonzero.
- **Compiling counterexample**: In `Papers/arxiv_2601_05153/SymmetricVolumeLimits.lean`, `Papers.arxiv_2601_05153.exists_counterexample_remark_3_2_fin2` constructs on `EuclideanSpace ℝ (Fin 2)` the unit disk $K = \overline{B}(0, 1)$, radial tent function $u(x) = \max(1 - |x|, 0) \in W^{1,1}(\mathbb{R}^2) \cap W^{1,\infty}(\mathbb{R}^2)$ ($u \ne 0$), $s = 1 / 2$, and $p = 4$ (so $p(1 - s) = 2 \ne 1$), proving that $0 < \mathrm{LHS} = \frac{2}{p(1-s)} \widetilde{V}_{-ps}(K, \Pi^{*,s}_p u)$ while $\mathrm{LHS} = \frac{1}{2} \int_{\mathbb{S}^1} \rho_K(\xi)^{2 + ps} \rho_{\Pi^{*,s}_p u}(\xi)^{-ps} \, d\sigma(\xi) < \int_{\mathbb{S}^1} \rho_K(\xi)^{2 + ps} \rho_{\Pi^{*,s}_p u}(\xi)^{-ps} \, d\sigma(\xi)$.
- **Formalization**: Restoring the prefactor $1 / (p(1 - s))$ on the middle spherical integral reconciles all three expressions (`Papers.arxiv_2601_05153.integral_anisoGagliardo_eq_integral_erayRadial` in `Papers/arxiv_2601_05153/SymmetricVolumeLimits.lean`).

#### 2. Alignment Condition in the Equality Case of Corollary 5.5 (p. 16, lines 1637–1638)

- **Compiled statement (`arXiv:2601.05153v1`, Corollary 5.5, p. 16)**: After stating the anisotropic $L^\infty$ Hölder and gradient Pólya–Szegő inequalities comparing $(f, K)$ on the left with $(f^\star, K^\star)$ on the right (where $K^\star$ is the centered Euclidean ball with $|K^\star| = |K|$), the final sentence reads:
  > *Equality in the above inequalities holds if $K$ is a centered ellipsoid and $f$ is a translate of $f^\star \circ \phi$ for some $\phi \in \mathrm{SL}(n)$.*
- **Issue**: Without an alignment hypothesis relating the ellipsoid $K$ and the volume-preserving linear transformation $\phi$ (namely $\phi(K) = K^\star$, i.e., $\|z\|_K = \|\phi z\|_{K^\star}$), equality fails even for a radial function $f = f^\star$ ($\phi = \mathrm{id} \in \mathrm{SL}(n)$) whenever $K$ is a non-spherical centered ellipsoid. Indeed, in Corollary 5.5 the right-hand side uses the symmetrized ball $K^\star$ rather than $K$ (in contrast to the purely `SL(n)`-invariant volume ratios of Corollary 5.6).
- **Compiling counterexample**: In `Papers/arxiv_2601_05153/PolyaSzegoInequalities.lean`, `Papers.arxiv_2601_05153.exists_counterexample_cor_PS_sup_unaligned_fin2` constructs on `EuclideanSpace ℝ (Fin 2)` the nonnegative, nonzero compactly supported radial tent function $u(x) = \max(1 - |x|, 0) \in W^{1,1}(\mathbb{R}^2) \cap W^{1,\infty}(\mathbb{R}^2)$ (satisfying $u^\star = u$ and $\phi = \mathrm{id} \in \mathrm{SL}(2)$) and the unit-area centered ellipse $K = \{x \in \mathbb{R}^2 \mid (x_0 / 2)^2 + (2 x_1)^2 \le 1\}$ (satisfying $K = \psi^{-1}(B^2)$ for $\psi \in \mathrm{SL}(2)$ and $K^\star = B^2$), and proves strict inequality across all three forms (`+`, `-`, and symmetric):
  - for every $s \in (0, 1)$, the symmetrized anisotropic $s$-Hölder seminorms satisfy $\mathrm{RHS} \le 1 < 2^s \le \mathrm{LHS}$;
  - at the endpoint $s = 1$, the spherical gradient supremum ratios satisfy $\mathrm{RHS} \le 1 < 2 \le \mathrm{LHS}$.
- **Formalization**: Requiring $K$ to be aligned with $\phi$ ($\|z\|_K = \|\phi z\|_{K^\star}$ for all $z$, in particular centered ellipsoids $K = \phi^{-1}(R B^n)$ for $R > 0$) restores exact equality in all parts of Corollary 5.5(i) and (ii), as proved in `anisoHolder{Pos,Neg,}Seminorm_schwarzSymmTop_compAffineSL_eq`, `sSup_sphere_linftyPolar{Pos,Neg,}Gauge_schwarzSymmTop_compAffineSL_eq`, `anisoHolder_ellipsoid_compAffineSL_eq`, and `sSup_sphere_linftyPolar_ellipsoid_compAffineSL_eq` (`Papers/arxiv_2601_05153/PolyaSzegoInequalities.lean`).

### Implicit Hypotheses Clarified

#### 1. Non-degeneracy Hypothesis ($f \ne 0$) in Corollary 5.6 (p. 17)

- **Compiled statement (`arXiv:2601.05153v1`, Corollary 5.6, p. 17)**: States the affine Pólya–Szegő inequalities for $|\Pi^{*,s}_{\infty,\pm} f|^{-s/n}$, $|\Pi^{*,s}_\infty f|^{-s/n}$, $|\Pi^*_{\infty,\pm} f|^{-1/n}$, and $|\Pi^*_\infty f|^{-1/n}$ for nonnegative $f \in W^{1,1}(\mathbb{R}^n) \cap W^{1,\infty}(\mathbb{R}^n)$ without explicitly writing $f \ne 0$.
- **Formalization**: The manuscript's proof of Corollary 5.6 invokes Theorem 4.1 and Proposition 5.3, which require $f \ne 0$ so that the polar projection bodies are bounded with positive finite volume and the negative-exponent volume powers are well-defined. The formalized inequalities in `Papers/arxiv_2601_05153/AffinePolyaSzego.lean` (`volume_fracLpPolar{Pos,Neg,}Body_rpow_ge`, `volume_fracLinftyPolar{Pos,Neg,}Body_rpow_ge`, and `volume_linftyPolar{Pos,Neg,}Body_rpow_ge`) include this implicit non-degeneracy hypothesis `hu : u ≠ 0`.

## Source & Attribution

- **Title**: *Power-law asymptotics of fractional $L^p$ polar projection bodies*
- **Author(s)**: Trí Minh Lê
- **Copyright**: Copyright © 2026 Trí Minh Lê (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05153 (`arXiv:2601.05153v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Coverage**: All compiled definitions, claims, lemmas, propositions, theorems, corollaries, double-limit diagrams (Figures 1–2), and mathematical remarks (Remarks 3.2, 3.3, 3.8, and 5.8) in `Tri_2025_PowerLaw_ProjectionBodies.tex` (v1) are formalized inside `namespace Papers.arxiv_2601_05153`.
- **Statement Discrepancies**: In Remark 3.2 (`Tri_2025_PowerLaw_ProjectionBodies.tex`, lines 461–467), the middle spherical integral omits the factor $1 / (p(1 - s))$; the amended identity and a 2D counterexample (`p = 4, s = 1 / 2`) are formalized in `Papers/arxiv_2601_05153/SymmetricVolumeLimits.lean`. The equality condition of Corollary 5.5 for a centered ellipsoid $K$ and a translate of $f^\star \circ \phi$ ($\phi \in \mathrm{SL}(n)$) requires the alignment condition $\phi(K) = K^\star$; an explicit two-dimensional counterexample and the sharp aligned repair are formalized in `Papers/arxiv_2601_05153/PolyaSzegoInequalities.lean` and documented in `## Formalization Notes`. In the proof displays (5.3) (Corollary 5.5, p. 16) and (5.4) (Corollary 5.6, p. 17), the formalized inequalities use the symmetrized body $K^\star$ matching the middle integral $\|x - y\|_{K^\star}^{n + ps}$ and the symmetral $|\Pi^{*,s}_p f^\star|^{-s/n}$ on the symmetric right-hand side.

## Module Map

### Supporting Library Modules (`PaperLib`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/Geometry/Convex/StarDualMixed/Basic.lean` | Extended ray gauges/radials, `IsStarSetBody`/`IsBoundedStarBody`, polar volume formula, `SL(E)` volume invariance |
| `PaperLib/Geometry/Convex/StarDualMixed/Dilation.lean` | $s$-scaled star dilation factor $\mathrm{dila}_s(K, L)$, inclusion infimum $\mathrm{dila}(K, L) = \inf\{\lambda > 0 \mid K \subseteq \lambda L\}$, volume-ratio inequality |
| `PaperLib/Geometry/Convex/StarDualMixed/DualMixedVolume.lean` | Dual mixed volumes $\widetilde{V}_q(K, L)$, negative/supercritical inequalities and dilate rigidity, power-law limit to $\mathrm{dila}_s$, continuity under spherical gauge convergence |
| `PaperLib/Analysis/Sobolev/AnisotropicPolyaSzego/Basic.lean` | Directional $W^{1,1} \cap W^{1,\infty}$ difference-quotient integrability, $L^p$ norm monotonicity/convergence, directional BBM limits, 2D compactly supported tent witness |
| `PaperLib/Analysis/Sobolev/AnisotropicPolyaSzego/Symmetrization.lean` | Schwarz symmetrization `schwarzFun` / `schwarzSymmTop` on $W^{1,\infty}$, $L^p$ norm preservation, $W^{1,1}$ preservation, `SL(E)` + translation equivariance `compAffineSL` |
| `PaperLib/Analysis/Sobolev/AnisotropicPolyaSzego/PolyaSzego.lean` | Anisotropic Hölder seminorms, anisotropic Pólya–Szegő inequalities for Hölder seminorms and fractional Gagliardo energies, aligned `SL(E)` equality |

### Paper Modules (`Papers/arxiv_2601_05153`)

| Module | Formalized Content |
|:--- |:--- |
| `Papers/arxiv_2601_05153.lean` | Root umbrella importing all modules of `Papers.arxiv_2601_05153` |
| `Papers/arxiv_2601_05153/PolarBodies.lean` | Definitions 3.1 & 3.4 (symmetric $L^p$/$L^\infty$ polar gauges and bodies), Claim 3.6, Proposition 3.5(ii)–(iii) |
| `Papers/arxiv_2601_05153/GaugeConvergence.lean` | Proposition 3.5(i), Proposition 3.7(i)–(iii), Remark 3.3 (gauge BBM), Remark 3.8(i)–(iii) |
| `Papers/arxiv_2601_05153/SymmetricVolumeLimits.lean` | Remark 3.2, (4.3), Remark 3.3 (volume/dual mixed volume BBM), Theorem 4.1, Theorem 4.2, Figure 1 (volume/dual mixed volume edges) |
| `Papers/arxiv_2601_05153/SymmetricDilationLimits.lean` | Definition 4.3, Theorem 4.4, Figure 2 ($\widetilde{V}_{-sp}^{1/p}$ edges), iterated limit commutativity $p \to \infty \leftrightarrow s \to 1^-$ |
| `Papers/arxiv_2601_05153/AsymmetricDefs.lean` | Definition 5.1 (asymmetric $L^p$/$L^\infty$ polar gauges and bodies), sign/reflection dualities, Lemma 5.2(iii) & classical asymmetric regularity |
| `Papers/arxiv_2601_05153/AsymmetricBodies.lean` | Lemma 5.2(i)–(ii), fractional asymmetric star-body regularity, uniform ball containment, asymmetric dilation-to-Hölder identities |
| `Papers/arxiv_2601_05153/AsymmetricAsymptotics.lean` | Asymmetric gauge convergence, uniform gauge bounds, asymmetric Gagliardo identities ((5.3)), Proposition 5.3, Proposition 5.4 |
| `Papers/arxiv_2601_05153/PolyaSzegoInequalities.lean` | Corollary 5.5 ((5.1)), finite-$p$ dual mixed volume Pólya–Szegő ((5.3) with $K^\star$), aligned `SL(E)` / ellipsoid equality, 2D unaligned counterexample |
| `Papers/arxiv_2601_05153/AffinePolyaSzego.lean` | Finite-$p$ affine fractional Pólya–Szegő ((5.4)), Corollary 5.6 + `SL(E)`/translation equality, Remark 5.8(1), 2D joint non-vacuity witness |
| `Papers/arxiv_2601_05153/EndpointIsoperimetric.lean` | Finite-$p$ functional affine fractional isoperimetric inequality ((5.10)), Corollary 5.7, subsequence rigidity, Remark 5.8(2) |
