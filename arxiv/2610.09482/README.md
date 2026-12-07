# Typical Expansive Measures for Infinite-Dimensional Maps (`arXiv:2610.09482v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gabriel Lacerda**, *"Typical expansive measures for infinite-dimensional
maps"*, `arXiv:2610.09482v1` (2026).

## Formalization Notes

**Paper:** Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1` (https://arxiv.org/abs/2610.09482).

All numbered theorems, propositions, lemmas, and corollaries in the compiled manuscript
(`main_v2.tex`, `arXiv:2610.09482v1`) hold as stated without modification. Below we record one
minor boundary-ball formalization note in Remark 2.1.

---

### 1. Open vs. Closed Coordinate Balls on the Right-Hand Side of Section 2, Remark 2.1

- **Source location:** `arXiv:2610.09482v1`, Section 2, Remark 2.1 (`main_v2.tex`, lines 193–199).
- **Statement in source:** For a compact metric space $(X, d)$, $\varepsilon > 0$, and
  $\hat{x} = (x_i)_{i \in \mathbb{Z}} \in X^{\mathbb{Z}}$ under the dyadically weighted shift
  metric $\rho(\hat{x}, \hat{y}) = \sum_{i \in \mathbb{Z}} d(x_i, y_i) / 2^{|i|}$, Remark 2.1
  writes
  \[
    \bigotimes_{i \in \mathbb{Z}} B_{\varepsilon / 3}(x_i)
    \subset \Gamma_\varepsilon(\hat{x})
    \subset \bigotimes_{i \in \mathbb{Z}} B_\varepsilon(x_i),
  \]
  with $B_\varepsilon(x) = \{y \in X : d(x, y) < \varepsilon\}$.
- **Discrepancy:** Because $\Gamma_\varepsilon(\hat{x}) = \{\hat{y} \in X^{\mathbb{Z}}:
  \forall k \in \mathbb{Z},\; \rho(\sigma^k(\hat{x}), \sigma^k(\hat{y})) \le \varepsilon\}$ uses a
  non-strict inequality (`main_v2.tex`, line 120), a point $\hat{y} \in X^{\mathbb{Z}}$ that agrees
  with $\hat{x}$ at every coordinate $i \neq 0$ and satisfies $d(x_0, y_0) = \varepsilon$ has
  $\rho(\sigma^k(\hat{x}), \sigma^k(\hat{y})) = \varepsilon / 2^{|k|} \le \varepsilon$ for all
  $k \in \mathbb{Z}$, so $\hat{y} \in \Gamma_\varepsilon(\hat{x})$ even though
  $y_0 \notin B_\varepsilon(x_0)$. (Note that Lemma 2.1 right above Remark 2.1 uses closed
  coordinate intervals $[\xi_i - \varepsilon, \xi_i + \varepsilon] \cap [0, 1]$ and is unaffected.)
- **Lean counterexample on the Hilbert cube:** In
  `Papers/arxiv-2610.09482/ShiftExpansiveness.lean`,
  `Papers.arxiv_2610_09482.exists_mem_twoSidedBowenClosedBall_notMem_pi_ball` and
  `Papers.arxiv_2610_09482.not_hilbertCube_twoSidedBowenClosedBall_subset_pi_ball` verify on the compact metric
  space $X = [0, 1]$ (`unitInterval`) at $\varepsilon = 1 / 2 > 0$ and $\hat{x} = \xi_* = (0)_{i
  \in \mathbb{Z}}$ that the sequence $\eta$ with $\eta_0 = 1 / 2$ and $\eta_i = 0$ for $i \neq 0$
  satisfies $\eta \in \Gamma_{1/2}(\xi_*)$ while $\eta \notin \prod_{i \in \mathbb{Z}}
  B_{1/2}(0)$.
- **Amended statement:** Replacing the open balls on the right-hand side by closed balls
  $\overline{B}_\varepsilon(x_i) = \{y \in X : d(x_i, y) \le \varepsilon\}$ (matching Lemma 2.1)
  holds for every compact metric space $(X, d)$, every $\varepsilon > 0$, and every
  $\hat{x} \in X^{\mathbb{Z}}$; this is proved as
  `Papers.arxiv_2610_09482.shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall` (together with the
  left-hand inclusions `Papers.arxiv_2610_09482.shiftWeighted_pi_ball_div_three_subset_twoSidedBowenClosedBall`
  and `Papers.arxiv_2610_09482.shiftWeighted_pi_closedBall_div_three_subset_twoSidedBowenClosedBall`) in
  `Papers/arxiv-2610.09482/ShiftExpansiveness.lean`.

## Source & Attribution

- **Title:** Typical expansive measures for infinite-dimensional maps
- **Author:** Gabriel Lacerda (Universidade Federal do Rio de Janeiro)
- **Copyright:** Copyright © 2026 Gabriel Lacerda, retained under the Creative Commons Attribution
  4.0 International license.
- **Source:** https://arxiv.org/abs/2610.09482 (formalized version: `arXiv:2610.09482v1`,
  `arXiv math.DS`, submitted 2026-10-07, updated 2026-10-08)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv-2610.09482/` (and
  umbrella `Papers/arxiv-2610.09482.lean`) together with this `README.md` are an
  AI-generated formal mathematical adaptation translating the definitions, statements, and proofs
  of `arXiv:2610.09482v1` into Lean 4. No endorsement by, or affiliation with, the original author
  or copyright holder is implied.

---

## Scope and Verification Summary

- **Axiomatic foundation:** Every definition, lemma, proposition, theorem, corollary, and
  mathematical remark in the compiled manuscript `arXiv:2610.09482v1` (Sections 1, 2, 2.1, and 2.2)
  is proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry` declarations and zero external `megatheorem` axioms.
- **Canonical carriers:**
  - The Hilbert cube $\mathbf{Q} = [0, 1]^{\mathbb{Z}}$ is represented as `ℤ → unitInterval` with
    its Tychonoff product topology `Pi.topologicalSpace`, Borel $\sigma$-algebra
    `MeasurableSpace.pi` (`Pi.borelSpace`), and dyadically weighted compatible metric
    $\rho(\xi, \eta) = \sum_{i \in \mathbb{Z}} |\xi_i - \eta_i| / 2^{|i|}$
    (`Papers.arxiv_2610_09482.hilbertCubeMetricSpace`), whose induced topology is definitionally
    `Pi.topologicalSpace`.
  - Infinite-dimensionality of $\mathbf{Q}$ is proved for genuine Lebesgue covering dimension
    (`¬ HasFiniteCoveringDim (ℤ → unitInterval)` and
    `Papers.arxiv_2610_09482.coveringDim_hilbertCube : coveringDim (ℤ → unitInterval) = ⊤`) via closed embeddings
    of all finite-dimensional cubes $[0, 1]^{n + 1}$.
  - The probability simplex $\mathcal{M}(X)$ with the weak* topology is Mathlib's
    `MeasureTheory.ProbabilityMeasure X` equipped with convergence in distribution, metrized by the
    Lévy–Prokhorov distance (`MeasureTheory.levyProkhorovDist` / `Dynamics.prokhorovOneSidedDist`).
  - Kolmogorov–Sinai dynamical entropy (`MeasureTheory.kolmogorovSinaiEntropy`), Bowen separated
    subset entropy (`Dynamics.sepSubsetEntropy`), and Lindenstrauss–Weiss upper and lower metric
    mean dimensions (`Dynamics.upperMetricMeanDim`, `Dynamics.lowerMetricMeanDim`) are proved directly
    from finite measurable partitions, dynamical refinements, and separated/spanning sets.

---

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2610.09482v1`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| **Section 1 & Section 2** — Hilbert cube $\mathbf{Q} = [0, 1]^{\mathbb{Z}}$, metric $\rho$ (`eq:metric_hilbert_cube`), shift $\sigma$, product Lebesgue measure $\mathfrak{L}$, Oxtoby–Ulam good measures $\nu$ & products $\mathfrak{N}$, shift invariance, full support, infinite covering dimension | `Papers/arxiv-2610.09482/Defs.lean` | `Papers.arxiv_2610_09482.hilbertCubeMetricSpace`, `Papers.arxiv_2610_09482.hilbertCubeShift`, `Papers.arxiv_2610_09482.hilbertCubeLebesgue`, `Papers.arxiv_2610_09482.IsGoodIntervalMeasure`, `Papers.arxiv_2610_09482.hilbertCubeProductMeasure`, `Papers.arxiv_2610_09482.measurePreserving_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.support_hilbertCubeLebesgue`, `Papers.arxiv_2610_09482.not_hasFiniteCoveringDim_hilbertCube`, `Papers.arxiv_2610_09482.coveringDim_hilbertCube` |
| **Lemma 2.1** (`lemma:caracterization-epsilon-close-orbit`) & **Remark 2.1** — Coordinate-box sandwiching of $\Gamma_\varepsilon(\xi)$ on $\mathbf{Q}$ and general compact shifts $X^{\mathbb{Z}}$ | `Papers/arxiv-2610.09482/ShiftExpansiveness.lean` | `Papers.arxiv_2610_09482.hilbertCube_pi_Icc_div_three_subset_twoSidedBowenClosedBall`, `Papers.arxiv_2610_09482.hilbertCube_twoSidedBowenClosedBall_subset_pi_Icc`, `Papers.arxiv_2610_09482.hilbertCube_twoSidedBowenClosedBall_sandwiched`, `Papers.arxiv_2610_09482.shiftWeighted_pi_ball_div_three_subset_twoSidedBowenClosedBall`, `Papers.arxiv_2610_09482.shiftWeighted_twoSidedBowenClosedBall_subset_pi_closedBall` |
| **Theorem A** (`theo:shift-map-measure-expansive`) & **Remark 2.2** — Measure-expansivity of $\sigma$ for $\mathfrak{L}$, for $\mathfrak{N} = \nu^{\mathbb{Z}}$, and for equicontinuous good-measure products; infinite-dimensional full-support witness and non-invariant expansive product witness | `Papers/arxiv-2610.09482/ShiftExpansiveness.lean` | `Papers.arxiv_2610_09482.isMeasureExpansiveWith_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.isMeasureExpansive_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.IsGoodIntervalMeasure.isMeasureExpansive_hilbertCubeShift_product`, `Papers.arxiv_2610_09482.isMeasureExpansive_hilbertCubeShift_of_compatible_metric`, `Papers.arxiv_2610_09482.exists_infiniteDim_compact_homeomorph_invariant_fullSupport_expansiveMeasure`, `Papers.arxiv_2610_09482.isMeasureExpansive_hilbertCubeShift_infinitePi_of_equicontinuous`, `Papers.arxiv_2610_09482.exists_isMeasureExpansive_hilbertCubeShift_not_measurePreserving` |
| **Theorem B** (`thm:full-support-expansive-measures-imply-densely-measure-expansive`) & Prokhorov metric (`eq:prohorov-metric-definition`) — Full-support expansive probability measure implies a weak*-dense $G_\delta$ subset of expansive probability measures | `Papers/arxiv-2610.09482/GenericStability.lean` (built on `PaperLib/Dynamics/MeasureExpansive/Genericity.lean`) | `Papers.arxiv_2610_09482.isDenselyMeasureExpansive_of_exists_fullSupport_probMeasure`, `Papers.arxiv_2610_09482.exists_dense_isGδ_expansiveMeasures_of_exists_fullSupport_probMeasure`, `Dynamics.prokhorovOneSidedDist_eq_levyProkhorovDist` |
| **Corollary 1** (`coro:dense_set_expansive_measures`) — Dense $G_\delta$ set $\mathcal{D} \subseteq \mathcal{M}(\mathbf{Q})$ of expansive probability measures for $\sigma$ | `Papers/arxiv-2610.09482/GenericStability.lean` | `Papers.arxiv_2610_09482.hilbertCubeDenseExpansiveSet`, `Papers.arxiv_2610_09482.isDenselyMeasureExpansive_hilbertCubeShift`, `Papers.arxiv_2610_09482.dense_hilbertCubeDenseExpansiveSet`, `Papers.arxiv_2610_09482.isGδ_hilbertCubeDenseExpansiveSet`, `Papers.arxiv_2610_09482.exists_dense_isGδ_expansiveMeasures_hilbertCubeShift` |
| **Proposition 2.1**, **Remark 2.3**, & **Corollary 2** (`coro:dense_topologically_stable_measures`) — Pseudo-orbit tracing property for $\sigma$ and topological stability of every measure in $\mathcal{D}$ | `Papers/arxiv-2610.09482/GenericStability.lean` (built on `PaperLib/Dynamics/MeasureExpansive/TopologicalStability.lean`) | `Papers.arxiv_2610_09482.hasPseudoOrbitTracing_hilbertCubeShift`, `Papers.arxiv_2610_09482.hilbertCubeShift_exists_pos_closedShadowedBy_coordZero`, `Papers.arxiv_2610_09482.isTopologicallyStableMeasure_of_mem_hilbertCubeDenseExpansiveSet`, `Papers.arxiv_2610_09482.IsMeasureExpansive.isTopologicallyStableMeasure_hilbertCubeShift`, `Papers.arxiv_2610_09482.exists_dense_isGδ_expansive_and_topologicallyStable_hilbertCubeShift` |
| **Subsection 2.1** (`lemma:ergodic-invariant-measure-infinite-entropy-is-expansive`, `remark:product-lebesgue-measure-infinite-entropy`, `lemma:product-lebesgue-measure-ergodic`) — Infinite-entropy ergodic expansivity via Brin–Katok local entropy, $m$-symbol Bernoulli factors $\psi_m$, $h_{\mathfrak{L}}(\sigma) = \infty$, ergodicity of $\mathfrak{L}$, and alternate proof of Theorem A | `Papers/arxiv-2610.09482/EntropyAlternate.lean` (built on `PaperLib/Dynamics/MeasureExpansive/{LocalEntropy,ProductShift}.lean`) | `Papers.arxiv_2610_09482.ergodic_infiniteEntropy_isMeasureExpansive`, `Papers.arxiv_2610_09482.hilbertCubeBernoulliFactor`, `Papers.arxiv_2610_09482.log_le_kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.kolmogorovSinaiEntropy_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.ergodic_hilbertCubeShift_lebesgue`, `Papers.arxiv_2610_09482.isMeasureExpansive_hilbertCubeShift_lebesgue_of_ergodic_infiniteEntropy` |
| **Subsection 2.2 (Proposition 2.2)** — Metric-mean-dimension expansiveness and proof that $\sigma : \mathbf{Q} \to \mathbf{Q}$ is not lower mmd-expansive | `Papers/arxiv-2610.09482/MeanDimShift.lean` (built on `PaperLib/Dynamics/MeasureExpansive/Basic.lean`) | `Papers.arxiv_2610_09482.hilbertCubeSubcube`, `Papers.arxiv_2610_09482.hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero`, `Papers.arxiv_2610_09482.lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one`, `Papers.arxiv_2610_09482.lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one`, `Papers.arxiv_2610_09482.not_isLowerMmdExpansive_hilbertCubeShift`, `Papers.arxiv_2610_09482.not_isUpperMmdExpansive_hilbertCubeShift`, `Papers.arxiv_2610_09482.not_isEntropyExpansive_hilbertCubeShift` |

---
