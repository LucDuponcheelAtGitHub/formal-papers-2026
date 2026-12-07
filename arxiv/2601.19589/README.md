# Identifiability of the Unnormalized Graph Laplace Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Susovan Pal, *"Identifiability of the Unnormalized Graph Laplace Operators"* (`arXiv:2601.19589v1`).

## Source & Attribution

- **Title**: *Identifiability of the Unnormalized Graph Laplace Operators*
- **Author(s)**: Susovan Pal
- **Copyright**: Copyright © 2026 Susovan Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19589 (`arXiv:2601.19589v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, theorem, corollary, remark, and counterexample in the compiled source (`main.tex`, `arXiv:2601.19589v1`) is formalized and proved completely with zero `sorry`s.
- Smooth compact manifolds without boundary are modeled canonically via `[TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]` over a finite-dimensional nontrivial real model `[FiniteDimensional ℝ E] [Nontrivial E]`, with Riemannian metrics `ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)` (`n : ℕ∞ω`) and smooth embeddings `Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) m ι` (`m = n + 1` when inducing metrics) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, without requiring an a priori `MetricSpace` typeclass on `M`.
- Connectedness (`[ConnectedSpace M]`) is stated where finite real-valued geodesic distance `(g.edist x y).toReal` is used (`finite_distance_determines_metric`, `intrinsicGraphLaplacian_eq_continuousGraphLaplacian`), whereas the `g.edist`-based intrinsic identifiability theorems (`intrinsic_metric_identifiable`, `intrinsic_joint_identifiable`) hold even without connectedness. Boundarylessness (`[I.Boundaryless]`) is stated wherever infinitesimal metric recovery is used (`distance_determines_metric`, `finite_distance_determines_metric`, `intrinsic_metric_identifiable`, `intrinsic_joint_identifiable`, `extrinsic_induced_metric_identifiable`, `extrinsic_joint_identifies_metric_and_density`).
- All declarations live inside `namespace Papers.arxiv_2601_19589`.

## Formalization Notes

None.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2601_19589`) | Summary |
| :--- | :--- | :--- |
| Eq. `(eq:discrete_GL)` | `discreteGraphLaplacian`, `discreteGraphLaplacian_def`, `discreteGraphLaplacian_const` | Discrete unnormalized graph Laplacian $(L_{n,t}f)(x) = \frac{1}{n t^{d/2+1}} \sum_j e^{-\ell(x,X_j)^2/t}(f(x) - f(X_j))$ |
| Eq. `(eq:continuous_GL)` | `continuousGraphLaplacian`, `continuousGraphLaplacian_def`, `continuousGraphLaplacian_const` | General continuous unnormalized graph Laplacian $(L_t f)(x) = \frac{1}{t^{d/2+1}} \int_M e^{-\ell(x,y)^2/t}(f(x) - f(y)) p(y)\,d\mu(y)$ |
| Sec. 1.2 (Extrinsic kernel & operator) | `extrinsicGaussianKernel`, `extrinsicGraphLaplacian`, `extrinsicGraphLaplacian_apply`, `extrinsicGraphLaplacian_eq_continuousGraphLaplacian` | Extrinsic Gaussian kernel $\exp(-\lVert \iota(x) - \iota(y)\rVert^2 / t)$ and operator $L^{\mathrm{ext}}_{t,p}(g;\iota)$ on $C(M, \mathbb{R})$ |
| Sec. 1.2 (Intrinsic kernel & operator) | `intrinsicGaussianKernel`, `intrinsicGraphLaplacian`, `intrinsicGraphLaplacian_apply`, `intrinsicGraphLaplacian_eq_continuousGraphLaplacian` | Intrinsic geodesic Gaussian kernel $\exp(-d_g(x, y)^2 / t)$ and operator $L^{(g)}_{t,p}$ on $C(M, \mathbb{R})$ |
| Lemma 2.1 `(lem:distance_determines_metric)` | `distance_determines_metric`, `finite_distance_determines_metric` | Geodesic distance function $d_{g_1} = d_{g_2}$ uniquely determines $g_1 = g_2$ |
| Theorem 2.2 `(thm:intrinsic_metric_identifiable)` | `intrinsic_metric_identifiable` | Intrinsic operator $L^{(g_1)}_{t,p} = L^{(g_2)}_{t,p}$ on compact $M$ without boundary identifies $g_1 = g_2$ |
| Theorem 2.3 `(thm:intrinsic_density_identifiable)` | `intrinsic_density_identifiable` | Intrinsic operator $L^{(g)}_{t,p_1} = L^{(g)}_{t,p_2}$ for fixed metric $g$ identifies $p_1 = p_2$ |
| Theorem 2.4 `(thm:intrinsic_joint_identifiable)` | `intrinsic_joint_identifiable` | Intrinsic operator $L^{(g_1)}_{t,p_1} = L^{(g_2)}_{t,p_2}$ on compact $M$ without boundary jointly identifies $g_1 = g_2$ and $p_1 = p_2$ |
| Theorem 3.1 `(thm:extrinsic_identifies_measure)` | `extrinsic_identifies_measure` | Extrinsic operator $L^{\mathrm{ext}}_{t,p_1}(g_1;\iota) = L^{\mathrm{ext}}_{t,p_2}(g_2;\iota)$ for fixed embedding $\iota$ identifies $p_1\,\mu_{g_1} = p_2\,\mu_{g_2}$ |
| Corollary 3.2 `(cor:extrinsic_identifies_volume)` | `extrinsic_identifies_volume` | Fixed $(\iota, p, t)$: extrinsic operator identifies volume measure $\mu_{g_1} = \mu_{g_2}$ |
| Corollary 3.3 `(cor:extrinsic_identifies_density)` | `extrinsic_identifies_density` | Fixed $(\iota, g, t)$: extrinsic operator identifies sampling density $p_1 = p_2$ |
| Remark 3.4 `(rem:extrinsic_metric_not_identifiable)` & Example 3.5 `(ex:torus_volume_same_metric_diff)` | `cliffordTorusEmbedding`, `isImmersion_cliffordTorusEmbedding`, `isSmoothEmbedding_cliffordTorusEmbedding`, `anisotropicTorusMetric`, `volume_anisotropicTorusMetric`, `torus_volume_same_metric_diff`, `extrinsic_metric_not_identifiable_on_torus` | On $\mathbb{T}^2 \hookrightarrow \mathbb{R}^4$, $g_1 = dx^2 + dy^2$ and $g_2 = a^2 dx^2 + a^{-2} dy^2$ ($a > 0, a \neq 1$) have $\mu_{g_1} = \mu_{g_2}$ and identical extrinsic graph Laplacians while $g_1 \neq g_2$ |
| Theorem 3.6 `(thm:extrinsic_induced_metric_identifiable)` | `inducedEuclideanMetric`, `extrinsic_induced_metric_identifiable` | For embedding-induced metrics $g_i = \iota_i^*\langle\cdot,\cdot\rangle$, $L^{\mathrm{ext}}_{t,p}(g_1;\iota_1) = L^{\mathrm{ext}}_{t,p}(g_2;\iota_2)$ identifies $\lVert\iota_1(x) - \iota_1(y)\rVert = \lVert\iota_2(x) - \iota_2(y)\rVert$ and $g_1 = g_2$ |
| Theorem 3.7 `(thm:extrinsic_fixed_embedding_identifies_density)` | `extrinsic_fixed_embedding_identifies_density` | Fixed embedding $\iota$ and induced metric $g$: $L^{\mathrm{ext}}_{t,p_1}(g;\iota) = L^{\mathrm{ext}}_{t,p_2}(g;\iota)$ identifies $p_1 = p_2$ |
| Theorem 3.8 `(thm:extrinsic_joint_identifies_metric_and_density)` | `extrinsic_joint_identifies_metric_and_density` | Embedding-induced metrics $g_i = \iota_i^*\langle\cdot,\cdot\rangle$: $L^{\mathrm{ext}}_{t,p_1}(g_1;\iota_1) = L^{\mathrm{ext}}_{t,p_2}(g_2;\iota_2)$ jointly identifies $\lVert\iota_1(x) - \iota_1(y)\rVert = \lVert\iota_2(x) - \iota_2(y)\rVert$, $g_1 = g_2$, $\mu_{g_1} = \mu_{g_2}$, and $p_1 = p_2$ |
| Joint non-vacuity witness | `joint_hypotheses_inhabited_on_torus` | Verifies joint satisfiability of all standing and local hypotheses (including probability density normalization, manifold non-degeneracy, smooth embedding, and self-recovery) on `UnitAddTorus (Fin 2)` |

## Module Layout

- `Papers/arxiv_2601_19589.lean`: public umbrella re-exporting all submodules.
- `Papers/arxiv_2601_19589/Operators.lean`: discrete and continuous graph Laplacians, intrinsic and extrinsic Gaussian kernels, pullback Euclidean metrics, operator bridge identities, and the Riesz–Markov–Kakutani + Dirac-mass operator reduction.
- `Papers/arxiv_2601_19589/Intrinsic.lean`: Lemma 2.1 and Theorems 2.2–2.4 (intrinsic identifiability of metric and sampling density).
- `Papers/arxiv_2601_19589/Extrinsic.lean`: Theorems 3.1, 3.6–3.8 and Corollaries 3.2–3.3 (extrinsic identifiability of weighted measure, volume form, density, and embedding-induced metric).
- `Papers/arxiv_2601_19589/TorusCounterexample.lean`: Remark 3.4, Example 3.5 on `UnitAddTorus (Fin 2)` with the Clifford torus smooth embedding into `ℝ⁴`, and the joint non-vacuity witness.
