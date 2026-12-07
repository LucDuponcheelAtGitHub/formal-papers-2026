# Continuity of the Magnitude for Finite Metric Spaces with Nonnegative Weightings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuki Hiyoshi, *"Continuity of the magnitude for finite metric spaces with nonnegative weightings"* (`arXiv:2608.30365`).

## Source & Attribution

- **Title**: *Continuity of the magnitude for finite metric spaces with nonnegative weightings*
- **Author(s)**: Yuki Hiyoshi
- **Copyright**: Copyright © 2026 Yuki Hiyoshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30365 (`arXiv:2608.30365v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, motivating counterexamples, and continuity/non-Lipschitz results from `arXiv:2608.30365` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture assumptions. Nonemptiness (`[Nonempty X]`) is made explicit for finite metric spaces embedded into Gromov--Hausdorff space (`GromovHausdorff.GHSpace`), and general matrix/metric nonnegative weighting theory together with Leinster's ultrametric magnitude theorem is developed in `PaperLib.Geometry.MetricMagnitude.Ultrametric`.

## Mathematical Overview

Let $(X, d_X)$ be a nonempty finite metric space with unit-scale zeta (similarity) matrix $Z_X = (e^{-d_X(x, y)})_{x, y \in X}$. A vector $w \in \mathbb{R}^X$ is a unit-scale weighting if $Z_X w = \mathbf{1}$, and $X$ admits a nonnegative weighting if such a $w$ exists with $w_x \ge 0$ for all $x \in X$; in that case $\mathrm{Mag}(X) = \sum_{x \in X} w_x \ge 1$.

1. **The space $\mathrm{FMet}_{\ge 0}$ and ultrametric spaces**: Equipping the set $\mathrm{FMet}_{\ge 0}$ of isometry classes of nonempty finite metric spaces admitting a nonnegative unit-scale weighting with the Gromov--Hausdorff distance $d_{\mathrm{GH}}$ yields a metric space (`FMetNonneg`). Every nonempty finite ultrametric space belongs to $\mathrm{FMet}_{\ge 0}$ and satisfies $1 \le \mathrm{Mag}(X) \le e^{\mathrm{diam}(X)}$.
2. **Independence from positive definiteness**:
   - $X = (\log \frac{3}{2}) K_{3, 3}$ admits the constant positive weighting $w \equiv 9 / 35$ (hence $X \in \mathrm{FMet}_{\ge 0}$ with $\mathrm{Mag}(X) = 54 / 35$), whereas $Z_X$ has eigenvalue $-1 / 9 < 0$ and is not positive definite.
   - $Y = (\log \frac{3}{2}) K_{1, 3}$ has positive definite similarity matrix $Z_Y$ (with eigenvalues $5 / 9$ of multiplicity $2$ and $(13 \pm 2\sqrt{31}) / 9 > 0$), whereas its unique weighting takes value $-1 / 5 < 0$ at the apex vertex, so $Y \notin \mathrm{FMet}_{\ge 0}$.
3. **Exponential ratio bounds and Lipschitz continuity of $\log \mathrm{Mag}$**: For any $X, Y \in \mathrm{FMet}_{\ge 0}$,
   $$e^{-2 d_{\mathrm{GH}}(X, Y)} \le \frac{\mathrm{Mag}(X)}{\mathrm{Mag}(Y)} \le e^{2 d_{\mathrm{GH}}(X, Y)},$$
   and hence $|\log \mathrm{Mag}(X) - \log \mathrm{Mag}(Y)| \le 2 d_{\mathrm{GH}}(X, Y)$, so $\log \mathrm{Mag} \colon \mathrm{FMet}_{\ge 0} \to \mathbb{R}$ is globally $2$-Lipschitz continuous.
4. **Local vs. global Lipschitz continuity of $\mathrm{Mag}$**: For any $X, Y \in \mathrm{FMet}_{\ge 0}$,
   $$|\mathrm{Mag}(X) - \mathrm{Mag}(Y)| \le 2 \mathrm{Mag}(Y) e^{2 d_{\mathrm{GH}}(X, Y)} d_{\mathrm{GH}}(X, Y),$$
   which implies that $\mathrm{Mag} \colon \mathrm{FMet}_{\ge 0} \to \mathbb{R}$ is locally Lipschitz continuous. However, comparing $A = \{*\}$ ($\mathrm{Mag}(A) = 1$) with $B_n = (\log(n - 1)) K_n$ for $n \ge 3$ ($\mathrm{Mag}(B_n) = n / 2$, $d_{\mathrm{GH}}(A, B_n) = \frac{1}{2}\log(n - 1)$) gives
   $$\frac{|\mathrm{Mag}(A) - \mathrm{Mag}(B_n)|}{d_{\mathrm{GH}}(A, B_n)} = \frac{n - 2}{\log(n - 1)} \to \infty \quad (n \to \infty),$$
   showing that $\mathrm{Mag}$ is not globally Lipschitz continuous on $\mathrm{FMet}_{\ge 0}$.

## Module Mapping

| Source section / result | Lean file | Key declarations |
|:--- |:--- |:--- |
| Top-level export | `Papers/arxiv_2608_30365.lean` | Exports `Defs`, `Examples`, `Continuity` |
| Section 2, Definition of $\mathrm{FMet}_{\ge 0}$ | `Papers/arxiv_2608_30365/Defs.lean` | `IsFMetNonneg`, `FMetNonneg`, `toFMetNonneg`, `FMetNonneg.mag`, `dist_fMetNonneg_eq`, `one_le_mag`, `mag_pos`, `toFMetNonneg_eq_iff` |
| Section 2, Ultrametric example | `Papers/arxiv_2608_30365/Defs.lean` | `ultrametric_hasNonnegWeighting`, `ultrametricToFMetNonneg`, `ultrametricToFMetNonneg_mag_bounds`, `twoPointUltrametricFMet` |
| Section 2, Scaled graph carrier | `Papers/arxiv_2608_30365/Defs.lean` | `ScaledGraph`, `scaledGraphEquiv`, `instMetricSpaceScaledGraph`, `scaledGraph_dist_eq` |
| Section 2, Example $(\log \frac{3}{2}) K_{3, 3}$ | `Papers/arxiv_2608_30365/Examples.lean` | `ScaledBipartite`, `ScaledK33`, `k33Weight`, `k33Weight_pos`, `k33Weight_isWeighting`, `scaledK33_mem_fMetNonneg`, `scaledK33FMet_mag`, `k33_hasEigenvalue_neg_one_ninth`, `scaledK33_not_isPosDef` |
| Section 2, Example $(\log \frac{3}{2}) K_{1, 3}$ | `Papers/arxiv_2608_30365/Examples.lean` | `ScaledK13`, `scaledK13_quadForm_eq`, `scaledK13_isPosDef`, `k13_two_le_finrank_eigenspace_five_ninths`, `k13_hasEigenvalue_plus`, `k13_hasEigenvalue_minus`, `k13Weight_unique`, `scaledK13_not_mem_fMetNonneg` |
| Section 3, Exponential magnitude ratio bounds | `Papers/arxiv_2608_30365/Continuity.lean` | `mag_ratio_bounds`, `fMetNonneg_mag_ratio_bounds` |
| Section 3, Global Lipschitz continuity of $\log \mathrm{Mag}$ | `Papers/arxiv_2608_30365/Continuity.lean` | `abs_log_mag_sub_le`, `lipschitzWith_log_mag`, `exists_lipschitzWith_log_mag` |
| Section 3, Local Lipschitz continuity & counterexample for $\mathrm{Mag}$ | `Papers/arxiv_2608_30365/Continuity.lean` | `abs_mag_sub_le`, `locallyLipschitz_mag`, `OnePoint`, `onePointFMet`, `ScaledComplete`, `scaledCompleteFMet`, `ghDist_onePoint_scaledComplete`, `ratio_onePoint_scaledComplete`, `tendsto_ratio_onePoint_scaledComplete`, `not_lipschitzWith_mag`, `not_global_lipschitz_mag` |
| Formalization notes record | `## Formalization Notes` | `None.` |
