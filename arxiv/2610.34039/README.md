# Uniform Continuity of Boundary Crossing for Convex Sets (`arXiv:2610.34039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Uniform Continuity of Boundary Crossing for Convex Sets* by Douglas S.
Bridges (`arXiv:2610.34039v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Uniform Continuity of Boundary Crossing for Convex Sets*
- **Author**: Douglas S. Bridges (School of Mathematics and Statistics, University of Canterbury,
  Christchurch, New Zealand)
- **Source**: `arXiv:2610.34039v1` (25 October 2026), https://arxiv.org/abs/2610.34039
- **Copyright**: Copyright © 2026 Douglas S. Bridges, retained under the source license below.
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (Legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" and "as-available" basis
  without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation
  of Liability) of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_34039/`,
  `Papers/arxiv_2610_34039.lean`, and the accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint `arXiv:2610.34039v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies an endorsement by
  Douglas S. Bridges or any licensor.

## Mathematical Scope

Given an open convex subset $C$ of a real normed vector space $X$, let
$$-C := \bigl\{x \in X : \exists \alpha > 0,\ \forall y \in C,\ \alpha \le \|x - y\|\bigr\}$$
denote its metric complement (`Metric.metricCompl C`), and write $K \Subset C$
(`Metric.IsWellContained K C`) when there exists $r > 0$ such that every point at distance $< r$
from $K$ belongs to $C$. For $\xi \in C$ and $z \in -C$, the segment
$[\xi, z] = \{t \xi + (1 - t) z : 0 \le t \le 1\}$ intersects the boundary $\partial C$
(`frontier C`) at the unique crossing parameter and boundary crossing point
$$\gamma_{\xi, z} := \inf\bigl\{t \in [0, 1] : t \xi + (1 - t) z \in C\bigr\} \in (0, 1), \qquad
  \varphi_C(\xi, z) := \gamma_{\xi, z} \xi + (1 - \gamma_{\xi, z}) z \in \partial C.$$

Every definition, theorem, lemma, and corollary of `arXiv:2610.34039v1` is formalized unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported
external axioms or unproved hypotheses:

- **Classical vs. constructive hypotheses**: Bridges works in Bishop's constructive analysis, where
  completeness of $X$ and density of $C \cup (-C)$ in $X$ are assumed to construct $\gamma_{\xi, z}$.
  Under standard Lean axioms, $\mathbb{R}$ is conditionally complete and $C \cup (-C) =
  C \cup (\overline{C})^c$ is dense in $X$ for every subset $C$ of any pseudometric space
  (`Metric.dense_union_metricCompl`), so all results are proved more generally on arbitrary real
  normed vector spaces `X` without requiring completeness of `X` or an explicit density assumption.
- **Infinite-dimensional intended-domain verification and hypothesis sharpness**: Beyond the paper's
  statements, `UniformContinuity.lean` instantiates the hypotheses simultaneously on the
  infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`)
  with $C = B(0, 2)$ and the non-compact well-contained closed unit ball $K = \overline{B}(0, 1)$,
  and establishes two planar counterexamples in $\mathbb{R}^2$ proving that neither boundedness of
  $C$ nor well-containedness $K \Subset C$ can be omitted.

## Module Structure & Source Correspondence

| Module | Contents & Source Results (`arXiv:2610.34039v1`) |
|:--- |:--- |
| `PaperLib/Topology/MetricSpace/WellContained.lean` | General pseudometric infrastructure for `Metric.metricCompl` ($-S$) and `Metric.IsWellContained` ($K \Subset S$): topological characterizations ($-S = (\overline{S})^c = \mathrm{int}(S^c)$), guarded `Metric.infDist` comparison, unconditional density `Metric.dense_union_metricCompl`, double complement `Convex.metricCompl_metricCompl_eq_self` on open convex sets, open/closed thickening equivalences, compactness criteria, Lipschitz preimages, and $\ell^2$ / $\mathbb{R}^2$ separation witnesses. |
| `Papers/arxiv_2610_34039/BoundaryCrossing.lean` | Definitions `Convex.boundaryCrossingTime` ($\gamma_{\xi, z}$) and `Convex.boundaryCrossing` ($\varphi_C$), affine/linear equivariance, **Theorem 1** (: `Convex.boundaryCrossingTime_and_boundaryCrossing_spec`, `Convex.exists_continuousOn_boundaryCrossingTime`, and atomic components for (i)–(iv), surjectivity onto $(0, 1)$ and $\partial C$, and pointwise continuity on $C \times (-C)$), **Lemma 3** (: `Convex.combo_mem_metricCompl_of_lt_boundaryCrossingTime`), and **Lemma 4** (: `Convex.lt_boundaryCrossingTime_and_lt_of_combo_mem`). |
| `Papers/arxiv_2610_34039/UniformContinuity.lean` | **Lemma 5** (: `Convex.ball_combo_mem_subset_inter_ball`, `Convex.ball_extrapolated_subset_metricCompl_inter_ball`, `Convex.ball_combo_subset_inter_and_metricCompl_inter`), explicit quantitative modulus `Convex.norm_boundaryCrossing_sub_lt_three_mul` ($\max(\|\xi - \xi'\|, \|z - z'\|) < \frac{\varepsilon r}{5R} \implies \|\varphi_C(\xi', z') - \varphi_C(\xi, z)\| < 3\varepsilon$), **Theorem 2** (: `Convex.uniformContinuousOn_boundaryCrossing`, `Convex.surjOn_and_uniformContinuousOn_boundaryCrossing`, `Convex.uniformContinuous_boundaryCrossingRestrict`), **Corollary 6** (: `Convex.uniformContinuousOn_boundaryCrossing_right`), infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witness (`Convex.uniformContinuousOn_boundaryCrossing_ell2`), and planar sharpness counterexamples (`Convex.not_uniformContinuousOn_boundaryCrossing_planarUpperHalfPlane`, `Convex.not_uniformContinuousOn_boundaryCrossing_planarOpenBox`). |
| `Papers/arxiv_2610_34039.lean` | Umbrella module re-exporting `BoundaryCrossing` and `UniformContinuity`. |

## Verification

From the repository root, build and verify with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_34039'
```
