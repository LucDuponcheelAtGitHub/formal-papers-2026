# Formalization of `arXiv:2603.17727v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional light cone* (`arXiv:2603.17727v1`), proving every compiled definition, construction, lemma, proposition, theorem, and corollary in `namespace Papers.arxiv_2603_17727` under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four repairable source discrepancies in `arXiv:2603.17727v1` are logged in `## Formalization Notes`, together with formalized counterexample theorems and amended results:

1. `BernsteinTypeTheoremsInLightCone.tex:514` (`HyperplaneGraphs.not_tendsto_horosphereGraph_literal_cos_cos_pi_div_two`): polar ray typed `(..., R \cos\theta)` in both coordinates instead of `(-c/(2a) + R \cos\theta, -d/(2a) + R \sin\theta)`.
2. `BernsteinTypeTheoremsInLightCone.tex:527` (`CodazziAndSecondForm.not_hyperplane_timelike_iff_meanCurvature_neg`): prose swapped `"timelike"` and `"spacelike"` relative to Eq. (3.7) and Lemma 3.6.
3. `BernsteinTypeTheoremsInLightCone.tex:649` (`LiouvillePosGlobal.not_su11_only_uniqueness_liouville_pos`): Fact 4.4 (2) stated uniqueness of `g : 𝒰 → ℂ̂ \ 𝕊¹` up to `SU(1,1)` alone, omitting the unit-circle inversion `w ↦ 1/w` (`swapGL`) interchanging `{|w| < 1}` and `{|w| > 1} ∪ {∞}`.
4. `BernsteinTypeTheoremsInLightCone.tex:699` (`CMCBernstein.not_isLightConeHypersphere_modelSphereSection`, `CMCBernstein.not_isLightConeHypersphere_range_modelSphereGraph`): prose after Eq. (4.10) described the punctured sphere as a `"hypersphere of \mathbb{Q}^3_+"`.

This note documents four repairable mathematical/typographical discrepancies identified in `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`, Akamine–Lee–Yang). Each discrepancy is accompanied by a verified counterexample theorem and the amended theorem in `namespace Papers.arxiv_2603_17727` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Polar Ray Formula in Asymptotic Limit (`BernsteinTypeTheoremsInLightCone.tex:514`, `arXiv:2603.17727v1`)

* **Printed claim (`BernsteinTypeTheoremsInLightCone.tex:514`)**: For `X(u, v) = (u, v, a(u² + v²) + b + cu + dv)` with `a > 0` and any `θ ∈ ℝ`, the preprint prints
  $$\lim_{R \to \infty} \Phi \circ X\left(-\frac{c}{2a} + R \cos \theta, -\frac{d}{2a} + R \cos \theta\right) = \begin{pmatrix} a^{-1} & 0 \\ 0 & 0 \end{pmatrix}.$$
* **Note**: The second coordinate repeats `R \cos \theta` instead of `R \sin \theta`. When `\theta = \pi/2`, `\cos(\pi/2) = 0`, so the curve degenerates to the constant point `\Phi(X(-c/(2a), -d/(2a)))` rather than diverging to `a^{-1} E_{11}`.
* **Counterexample (`HyperplaneGraphs`)**:
  * `Papers.arxiv_2603_17727.not_tendsto_horosphereGraph_literal_cos_cos_pi_div_two` proves that for `a = b = 1`, `c = d = 0`, and `θ = π/2`, the literal `(\cos\theta, \cos\theta)` curve is constant at `halfSpaceBase 0 = diag(0, 1)` and does not converge to `1⁻¹ • northRayMatrix = diag(1, 0)`.
* **Verified repair (`HyperplaneGraphs`)**:
  * `Papers.arxiv_2603_17727.tendsto_horosphereGraph_hyperplaneHeight_northRay` proves the limit `a⁻¹ • northRayMatrix` along the corrected polar ray `(-c/(2a) + R \cos \theta, -d/(2a) + R \sin \theta)` (for every `θ : ℝ` and `a > 0`).

### 2. Hyperplane Causal Type vs. Sign of Mean Curvature (`BernsteinTypeTheoremsInLightCone.tex:527`, `arXiv:2603.17727v1`)

* **Printed claim (`BernsteinTypeTheoremsInLightCone.tex:527`)**: Immediately following Eq. (3.7), which states `H = (-4ab + c² + d²)/2 = ⟨\vec{n}, \vec{n}⟩ / 2`, the prose states:
  > *Thus $\Pi$ is timelike, lightlike or spacelike if and only if $H < 0$, $H = 0$ or $H > 0$, respectively.*
* **Note**: Because the ambient metric has signature `(-, +, +, +)`, a hyperplane `\Pi = \{ x \in \mathbb{L}^4 : \langle x, \vec{n} \rangle = 1 \}` is spacelike (positive definite induced metric, intersecting `\mathbb{Q}^3_+` in a sphere) precisely when `\langle \vec{n}, \vec{n} \rangle < 0` (`H < 0`), and timelike (Lorentzian induced metric, intersecting `\mathbb{Q}^3_+` in a hypersphere) precisely when `\langle \vec{n}, \vec{n} \rangle > 0` (`H > 0`). Thus line 527 swaps `"timelike"` and `"spacelike"`, contradicting both Eq. (3.7) and Lemma 3.6 directly below it (lines 529–535).
* **Counterexample (`CodazziAndSecondForm`)**:
  * `Papers.arxiv_2603_17727.not_hyperplane_timelike_iff_meanCurvature_neg` proves that the literal equivalence `(∀ z, H(z) < 0) ↔ 0 < ⟨\vec{n}, \vec{n}⟩` is false, witnessed by `a = b = 1, c = d = 0` (`H = -2 < 0` while `⟨\vec{n}, \vec{n}⟩ = -4 < 0`, a spacelike hyperplane).
* **Verified repair (`HyperplaneGraphs`)**:
  * `Papers.arxiv_2603_17727.meanCurvature_hyperplaneHeight` and `Papers.arxiv_2603_17727.totallyUmbilic_cmc_sign_iff` establish `H = ⟨\vec{n}, \vec{n}⟩ / 2` and Lemma 3.6 (`H = 0` iff horosphere / lightlike, `H < 0` iff sphere / spacelike, `H > 0` iff hypersphere / timelike).

### 3. `SU(1,1)` vs. Unit-Circle Inversion in Fact 4.4 (2) (`BernsteinTypeTheoremsInLightCone.tex:649`, `arXiv:2603.17727v1`)

* **Printed claim (`BernsteinTypeTheoremsInLightCone.tex:649`)**: In Fact 4.4 (2), for a solution `\omega` of `c e^{-2\omega} \omega_{z\bar{z}} = 1` (`c > 0`) on a simply connected domain `\mathcal{U} \subseteq \mathbb{C}`, a meromorphic immersion `g : \mathcal{U} \to \hat{\mathbb{C}} \setminus \mathbb{S}^1` satisfying Eq. (4.7) (`e^\omega = \sqrt{c} |g_z| / |1 - |g|^2|`) is stated to be:
  > *unique up to Möbius transformations $g \mapsto B \star g$ for $B \in SU(1,1)$.*
* **Note**: Every `B \in SU(1,1)` preserves each connected component `\{|w| < 1\}` and `\{|w| > 1\} \cup \{\infty\}` of `\hat{\mathbb{C}} \setminus \mathbb{S}^1`, whereas Eq. (4.7) is also invariant under the unit-circle inversion `w \mapsto 1/w` (`swapGL`), which swaps the two components. Thus two developing maps landing in opposite components are related by `(swapGL * B) \star g₁`, not by any `B \in SU(1,1)` alone.
* **Counterexample (`LiouvillePosGlobal`)**:
  * `Papers.arxiv_2603_17727.not_su11_only_uniqueness_liouville_pos` exhibits `c = 1`, `\mathcal{U} = \mathrm{ball}(0, 1)`, `\omega(z) = -\ln(1 - |z|^2)`, `g₁(z) = z`, and `g₂(z) = 1/z = swapGL \star z`: both satisfy `c e^{-2\omega}\omega_{z\bar{z}} = 1` and Eq. (4.7), yet no `B \in SU(1,1)` satisfies `g₂ = B \star g₁` on `\mathrm{ball}(0, 1)`.
* **Verified repair (`LiouvillePos`, `LiouvillePosGlobal`)**:
  * `Papers.arxiv_2603_17727.psu11_rigidity_onePoint` and `Papers.arxiv_2603_17727.liouville_pos_classification` establish uniqueness up to `SU(1,1)` (within the same component) together with `swapGL · SU(1,1)` (between opposite components).

### 4. Sphere vs. Hypersphere in Proposition 4.8 (`BernsteinTypeTheoremsInLightCone.tex:699`, `arXiv:2603.17727v1`)

* **Printed claim (`BernsteinTypeTheoremsInLightCone.tex:699`)**: In Proposition 4.8, for `H < 0`, the graph (4.10)
  $$\mathbb{C} \ni z \mapsto \frac{\sqrt{-2/H}}{1 + z\bar{z}} \begin{pmatrix} z\bar{z} & z \\ \bar{z} & 1 \end{pmatrix}$$
  is described on line 699 as:
  > *It is in fact a hypersphere of $\mathbb{Q}^3_+$.*
* **Note**: In the paper's Definition 3.1 and Lemma 3.6 (`H < 0` iff sphere; `H > 0` iff hypersphere), a surface of `\mathbb{Q}^3_+` with constant mean curvature `H < 0` is a **sphere** (cut out by a spacelike hyperplane), whereas a hypersphere has `H > 0` (cut out by a timelike hyperplane). Indeed, Eq. (4.10) has height `t(z) = \sqrt{-H/2}(|z|^2 + 1)`, so its image is a punctured sphere (the sphere minus the north-pole point `a^{-1} E_{11}`).
* **Verified counterexamples (`CMCBernstein`)**:
  * `Papers.arxiv_2603_17727.not_isLightConeHypersphere_modelSphereSection` proves that for every `H₀ < 0`, the ambient hyperplane section `lorentzHyperplane (hyperplaneNormal a a 0 0) 1 ∩ lightConePos` (`a = \sqrt{-H₀/2}`) is not a hypersphere of `\mathbb{Q}^3_+`.
  * `Papers.arxiv_2603_17727.not_isLightConeHypersphere_range_modelSphereGraph` proves that the graph image `Set.range (horosphereGraph (modelSphereHeight H₀))` itself is neither a hypersphere nor an unpunctured sphere of `\mathbb{Q}^3_+` (it lacks the single point `a⁻¹ • northRayMatrix`).
* **Verified repair (`CMCBernstein`, `IdealBoundaryCorollary`)**:
  * `Papers.arxiv_2603_17727.isLightConeSphere_modelSphereSection`, `Papers.arxiv_2603_17727.prop_negative_cmc_bernstein`, and `Papers.arxiv_2603_17727.bernstein_cmc_graph_theorem` formalize the true geometric conclusion that the graph image is congruent to a punctured sphere of `\mathbb{Q}^3_+`, and `Papers.arxiv_2603_17727.coro_idealBoundary_bijective_cmc` recovers the unpunctured sphere in Corollary 1.1.

## Source & Attribution

- **Title**: *Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional light cone*
- **Author(s)**: Shintaro Akamine, Wonjoo Lee, Seong-Deog Yang
- **Copyright**: Copyright © 2026 Shintaro Akamine, Wonjoo Lee, Seong-Deog Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17727 (`arXiv:2603.17727v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Classical Prerequisites

External classical ingredients used by the paper—Picard's little theorem (`Complex.range_eq_univ_or_exists_eq_compl_singleton`), Liouville's theorem, the Riemann mapping theorem, and simply connected holomorphic ODE integration—are proved in Lean via `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2603_17727` (`Papers/arxiv-2603.17727.lean`) | Public umbrella exporter for all 16 paper modules |
| `Papers.arxiv_2603_17727.Models` | Hermitian model `Herm(2, ℂ) ≃ₗ[ℝ] ℝ⁴` of $\mathbb{L}^4$, light cones $\mathbb{Q}^3_\pm$, $\mathrm{Isom}(\mathbb{Q}^3_+)$, ideal boundary $\partial^\infty \mathbb{Q}^3_+$, stereographic punctured-ball and upper half-space models, horosphere graphs, and hyperplane sections |
| `Papers.arxiv_2603_17727.ComplexSchwarzian` | Planar Wirtinger derivatives, simply connected holomorphic primitives and logarithms, meromorphic immersions into $\hat{\mathbb{C}}$, $\mathrm{GL}(2,\mathbb{C})$ invariance and $\mathrm{SL}(2,\mathbb{C})$ kernel of `riemannSphereSchwarzian`, and entire Liouville–Schwarzian rigidity |
| `Papers.arxiv_2603_17727.SurfaceGeometry` | Lightlike Gauss map $G$, first and second fundamental forms, conformal parameters, $H$, $Q$, $K$, and the first two Gauss–Weingarten equations |
| `Papers.arxiv_2603_17727.GraphCurvature` | Third Gauss–Weingarten equation, Gauss equation $2\omega_{z\bar{z}} = H e^{2\omega}$, ZMC harmonicity, and explicit $G$, $Q$, $H$, and $H^2 - K$ formulas for horosphere graphs |
| `Papers.arxiv_2603_17727.HyperplaneSections` | Totally umbilic and totally geodesic classification (Proposition 3.2) and $\mathrm{SL}(2,\mathbb{C})$ congruence of parallel horospheres |
| `Papers.arxiv_2603_17727.HyperplaneGraphs` | Hyperplane normal and quadratic height $t = a|z|^2 + b + cu + dv$, section and entire-graph classifications (Lemmas 3.4 and 3.5), asymptotic ray limit, mean curvature $H = (-4ab+c^2+d^2)/2$, Lemma 3.6, and Corollary 3.7 |
| `Papers.arxiv_2603_17727.CodazziAndSecondForm` | Codazzi equation $H_z = 2 Q_{\bar{z}} e^{-2\omega}$, CMC iff $Q$ holomorphic, ZMC flatness $\Delta\omega = 0$, explicit horosphere graph second fundamental form, and totally umbilic/geodesic hyperplane properties |
| `Papers.arxiv_2603_17727.LiouvilleNeg` | Conformal equations in $\omega = -\ln\tau$ and Fact 4.4 (1): Liouville classification for $c e^{-2\omega} \omega_{z\bar{z}} = -1$ ($c > 0$) up to $\mathrm{SU}(2)$ |
| `Papers.arxiv_2603_17727.LiouvillePos` | $\mathrm{SU}(1,1)$ Möbius geometry, hyperbolic developing maps into $\hat{\mathbb{C}} \setminus \mathbb{S}^1$, and $\mathrm{PSU}(1,1)$ rigidity |
| `Papers.arxiv_2603_17727.LiouvillePosLocal` | Local Fuchsian power-series developing maps into the unit disk for $C^2$ curvature `-1` conformal metrics |
| `Papers.arxiv_2603_17727.LiouvillePosGlobal` | Non-existence of global developing maps and global $c e^{-2\omega}\omega_{z\bar{z}} = 1$ solutions on $\mathbb{C}$, plus Fact 4.4 (2) classification on simply connected domains |
| `Papers.arxiv_2603_17727.ZMCBernstein` | Section 4.1: Lemma 4.1 (`exists_zmc_holomorphic_map`, `zmc_holomorphic_map_unique`), Proposition 4.2 (`entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature`), and Corollary 4.3 (`entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero`) |
| `Papers.arxiv_2603_17727.CMCRepresentation` | Section 4.2: Lemma 4.5 (`cmc_graph_representation_neg`, `cmc_graph_representation_pos`), Remark 4.6 (`coshHorosphereGraph`), and Lemma 4.7 (`schwarzian_eq_two_mul_hopfDiff_spherical`, `_hyperbolic`) |
| `Papers.arxiv_2603_17727.CMCBernstein` | Congruence of all horospheres, conformal second fundamental form in $\omega$, Proposition 4.8 (`prop_negative_cmc_bernstein`), Proposition 4.9 (`not_exists_entire_cmc_pos_horosphereGraph`), and Main Theorem (`bernstein_cmc_graph_theorem`) |
| `Papers.arxiv_2603_17727.ChartReparametrization` | Intrinsic `C³` spacelike CMC surfaces `IsSpacelikeCMCSurface`, $\mathrm{SL}(2,\mathbb{C})$ curvature invariance, holomorphic chart invariance, and chart-to-graph local reparametrization |
| `Papers.arxiv_2603_17727.IdealBoundaryCorollary` | Non-bijectivity of $\pi$ on horospheres, **Corollary 1.1** (`coro_idealBoundary_bijective_cmc`), converse for spheres of $\mathbb{Q}^3_+$, and non-vacuity witnesses |

## Theorem & Construction Correspondence

| Source Reference (`BernsteinTypeTheoremsInLightCone.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1: $\mathbb{Q}^3_+$, $\partial^\infty\mathbb{Q}^3_+$, $\pi$ | `lightConePos`, `lightlikeRay`, `IdealBoundary`, `idealProj` (`Models`) |
| Sec. 1 Main Theorem | `bernstein_cmc_graph_theorem` (`CMCBernstein`) |
| Sec. 1 Corollary 1.1 | `coro_idealBoundary_bijective_cmc`, `not_bijective_idealProj_of_isLightConeHorosphere`, `isSpacelikeCMCSurface_and_idealProj_bijective_of_isLightConeSphere` (`IdealBoundaryCorollary`) |
| Sec. 2.1: $\mathrm{Herm}(2,\mathbb{C})$, $\mathbb{Q}^3_\pm$, $\varphi_A$, $\varphi_-$, $\mathrm{Isom}(\mathbb{Q}^3_+)$ | `hermMatrix`, `hermInner`, `lightConePos`, `lightConeNeg`, `sl2Action`, `hermReflect`, `lightConeIsomGroup`, `AreCongruentInLightCone` (`Models`) |
| Sec. 2.2 & Fig. 1–2: $\Pi$, $B$, $S^2$ | `stereoProj`, `puncturedBall`, `unitSphereR3`, `stereoProjEquiv`, `idealBoundarySphereEquiv` (`Models`) |
| Sec. 2.3 & Eqs. (2.1)–(2.3) | `northRayMatrix`, `puncturedLightConePos`, `halfSpaceMap`, `halfSpaceEquiv`, `halfSpaceMetric_pullback`, `horosphereGraph` (`Models`) |
| Sec. 2.4 (Eqs. (2.4)–(2.8)) | `IsLightlikeGaussMapOn`, `firstFundForm`, `secondFundForm`, `meanCurvature`, `hopfDiff`, `gaussianCurvature`, `gaussWeingarten_ZZ`, `gaussWeingarten_ZZbar` (`SurfaceGeometry`); `gaussWeingarten_G_Z`, `gauss_equation`, `graphGaussMap`, `hopfDiff_horosphereGraph`, `meanCurvature_horosphereGraph`, `gaussianCurvature_horosphereGraph` (`GraphCurvature`); `codazzi_equation`, `differentiableOn_hopfDiff_iff_isCMCSurfaceOn`, `complexLaplacian_eq_zero_of_isZMCSurfaceOn`, `secondFundForm_horosphereGraph` (`CodazziAndSecondForm`) |
| Sec. 3.1 Def. 3.1 & congruence | `lorentzHyperplane`, `IsLightConeSphere`, `IsLightConeHorosphere`, `IsLightConeHypersphere`, `standardHorosphere`, `parallelHorosphere` (`Models`); `areCongruentInLightCone_parallelHorosphere` (`HyperplaneSections`); `areCongruentInLightCone_of_isLightConeHorosphere` (`CMCBernstein`) |
| Sec. 3.1 Prop. 3.2 | `totallyUmbilic_classification`, `totallyGeodesic_classification` (`HyperplaneSections`) |
| Sec. 3.2, Fig. 3, Lemmas 3.4–3.6, Cor. 3.7 | `hyperplane_punctured_section_classification`, `isEntireHorosphereGraph_hyperplaneHeight_iff`, `tendsto_horosphereGraph_hyperplaneHeight_northRay`, `meanCurvature_hyperplaneHeight`, `totallyUmbilic_cmc_sign_iff`, `entire_totallyUmbilic_meanCurvature_nonpos` (`HyperplaneGraphs`) |
| Sec. 4 (Eqs. (4.1), (4.2), (4.5)) | `hopfDiff_horosphereGraph_exp_neg`, `meanCurvature_horosphereGraph_exp_neg`, `meanCurvature_sq_sub_gaussianCurvature_exp_neg` (`LiouvilleNeg`); `secondFundForm_horosphereGraph_exp_neg` (`CMCBernstein`) |
| Sec. 4.1 Lemma 4.1, Prop. 4.2, Cor. 4.3 | `exists_zmc_holomorphic_map`, `zmc_holomorphic_map_unique`, `gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq`, `entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature`, `entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero`, `entire_zmc_graph_eq_horosphere_of_neg_exceptional_value` (`ZMCBernstein`) |
| Sec. 4.2 Fact 4.4 | `liouville_neg_classification` (`LiouvilleNeg`); `liouville_pos_classification` (`LiouvillePosGlobal`) |
| Sec. 4.2 Lemma 4.5, Remark 4.6, Lemma 4.7 | `cmc_graph_representation_neg`, `cmc_graph_representation_pos`, `coshHorosphereGraph`, `meanCurvature_coshHorosphereGraph`, `not_bddBelow_gaussianCurvature_coshHorosphereGraph`, `schwarzian_eq_two_mul_hopfDiff_spherical`, `schwarzian_eq_two_mul_hopfDiff_hyperbolic` (`CMCRepresentation`) |
| Sec. 4.2 Prop. 4.8, Prop. 4.9 | `prop_negative_cmc_bernstein`, `not_exists_entire_cmc_pos_horosphereGraph` (`CMCBernstein`) |

*Figures 1–3* (`figure1.tex`–`figure3.tex`) illustrate the half-space and punctured-ball models, the ideal-boundary projection $\pi$, horosphere graphs, and the six hyperplane-section cases (`S-i`, `L-i`, `L-ii`, `T-i`, `T-ii`, `T-iii`) established in `Models` and `HyperplaneGraphs`.
