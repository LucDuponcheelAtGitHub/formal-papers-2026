# Formalization of `openai-math-332-metric-markov-cotype`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of *Metric Markov Cotype Two of $\ell_1$*, establishing the explicit metric Markov cotype two bound $N_2(\ell_1) \le 12\sqrt{21}$, its stationary-chain strengthening, the complex extension $N_2(\ell_1(\mathbb{C})) \le 12\sqrt{42}$, and the universal-constant Lipschitz extension theorem from subsets of real Hilbert spaces into $\ell_1$ (with explicit constant $K = 72\sqrt{14}$).

## Source & Attribution

- **Title:** Metric Markov Cotype Two of $\ell_1$
- **Author:** OpenAI
- **Date:** October 5, 2026
- **Repository:** <https://github.com/openai/math> (commit `231fff3d8465`)
- **Source:** <https://github.com/openai/math/tree/231fff3d8465/preprints/Metric-Markov-Cotype-Two-of-l1-October-5-2026>
- **License:** `Apache-2.0` (<https://www.apache.org/licenses/LICENSE-2.0>). This Lean 4 formalization is an independent derivative adaptation licensed under Apache-2.0; the source author has not been contacted and has not endorsed this formalization.

## Main Results

All declarations live in the namespace `Papers.openai_math_332_metric_markov_cotype`.

| Source Item | Location | Lean Declaration | Module |
| :--- | :--- | :--- | :--- |
| Definition 1.1, Eq. (1.1) | `main.tex:71-83` | `HasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst` | [`Defs.lean`](Papers/openai_math_332_metric_markov_cotype/Defs.lean) |
| Theorem 1.2 | `main.tex:88-93` | `ellOneReal_hasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst_ellOneReal_le` | [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) |
| Lemma 2.1, Eqs. (2.1)–(2.5) | `main.tex:200-240` | `exists_finite_cut_representation` | [`Cuts.lean`](Papers/openai_math_332_metric_markov_cotype/Cuts.lean) |
| Lemma 3.1, Eqs. (3.1)–(3.3) | `main.tex:290-319` | `cubicFlatMap_sq_weightedL1Norm_le` (via `cubicFlatMap_weightedL1Norm_le`, `quarticPotential_remainder_eq`) | [`FlatPotential.lean`](Papers/openai_math_332_metric_markov_cotype/FlatPotential.lean) |
| Corollary 3.2, Eq. (3.4) | `main.tex:345-358` | `martingale_cubicFlatMap_energy_le` | [`FlatPotential.lean`](Papers/openai_math_332_metric_markov_cotype/FlatPotential.lean) |
| Lemma 4.1, Eqs. (4.1)–(4.4) | `main.tex:385-418` | `geom_endpoint_sq_dist_le_cesaro` (matrix form: `stepSqDisp_geom_le_cesaro`) | [`Comparison.lean`](Papers/openai_math_332_metric_markov_cotype/Comparison.lean) |
| Eqs. (5.1)–(5.5) | `main.tex:458-523` | `resolventMatrix_isStochasticMatrix`, `resolventVec_harmonic`, `stopped_walk_energy_le` | [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) |
| Remark 5.1 | `main.tex:557-563` | `stationary_metricMarkovCotypeTwo_ellOneReal` | [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) |
| Eq. (5.6) | `main.tex:577-579` | `modifiedPoint_eq_expected_coordMedian_sum`, `modifiedPoint_eq_expected_coordMedian` | [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) |
| Corollary 6.1 | `main.tex:596-599` | `ellOneComplex_hasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst_ellOneComplex_le` | [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) |
| Corollary 6.2 | `main.tex:627-633` | `exists_lipschitzWith_extension_hilbert_to_ellOneReal`, `exists_lipschitz_extension_hilbert_to_ellOneReal` | [`Extension.lean`](Papers/openai_math_332_metric_markov_cotype/Extension.lean) |

Additional supporting and sanity-check declarations:

- `innerProductSpace_hasMarkovTypeTwo_one` and `exists_lipschitzWith_extension_to_ellOneReal` in [`Extension.lean`](Papers/openai_math_332_metric_markov_cotype/Extension.lean) formalize the two external theorems cited in Section 6 (Ball 1992 and Mendel–Naor 2013, Corollary 1.13, specialized to target `ellOneReal`).
- `exists_nondegenerate_reversible_chain` and `one_div_sqrt_five_le_metricMarkovCotypeTwoConst_ellOneReal` in [`Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean) verify non-vacuity and a positive lower bound $N_2(\ell_1) \ge 1/\sqrt{5}$.
- `lipConst_three_mul` in [`Extension.lean`](Papers/openai_math_332_metric_markov_cotype/Extension.lean) confirms that `lipConst` does not collapse to `0`.

## Module Structure

- [`Papers/openai_math_332_metric_markov_cotype/Defs.lean`](Papers/openai_math_332_metric_markov_cotype/Defs.lean): Sequence spaces `ellOneReal` and `ellOneComplex`, Markov matrix predicates, metric Markov cotype two, Markov type two, `lipConst`, weighted cut norms, the quartic potential, and the cubic flat map $\phi(r) = 3r^2 - 2r^3$.
- [`Papers/openai_math_332_metric_markov_cotype/Cuts.lean`](Papers/openai_math_332_metric_markov_cotype/Cuts.lean): Finite cut decomposition, threshold representation of the three-point real median, and Lemma 2.1.
- [`Papers/openai_math_332_metric_markov_cotype/FlatPotential.lean`](Papers/openai_math_332_metric_markov_cotype/FlatPotential.lean): Pointwise increment and quartic remainder identities, Lemma 3.1, the finite-dimensional inner product space `WeightedCutSpace`, and Corollary 3.2 for Mathlib martingales.
- [`Papers/openai_math_332_metric_markov_cotype/Comparison.lean`](Papers/openai_math_332_metric_markov_cotype/Comparison.lean): Stationary Markov chain cylinder-law predicate `IsStationaryMarkovChain`, subadditivity of root mean-squared displacement, and the geometric-versus-Cesaro comparison (Lemma 4.1).
- [`Papers/openai_math_332_metric_markov_cotype/Main.lean`](Papers/openai_math_332_metric_markov_cotype/Main.lean): Stopped-walk resolvent construction, energy estimate, Remark 5.1, Theorem 1.2, the expected coordinatewise three-median formula Eq. (5.6), Corollary 6.1, and non-vacuity witnesses.
- [`Papers/openai_math_332_metric_markov_cotype/Extension.lean`](Papers/openai_math_332_metric_markov_cotype/Extension.lean): Self-contained proof of Markov type two with constant $1$ for real inner product spaces (Ball 1992), finite-extension separation and compactness argument for Lipschitz extensions into `ellOneReal` (Mendel–Naor 2013, Corollary 1.13), and Corollary 6.2 with explicit constant $72\sqrt{14}$.

## Formalization Notes

- **Sequence indexing.** The manuscript (`main.tex:59-63`) indexes $\ell_1$ by $\{1, 2, \dots\}$; this formalization uses Mathlib's canonical `lp (fun _ : ℕ ↦ ℝ) 1` (and `ℂ`), which is isometrically isomorphic by reindexing via `Equiv.pnatEquivNat`.
- **Optimal constant codomain.** `metricMarkovCotypeTwoConst` is valued in `ℝ≥0∞` so that spaces without finite metric Markov cotype two naturally take value `⊤`.
- **Lemma 2.1 (`main.tex:200-222`).** `exists_finite_cut_representation` includes the paper's standing hypothesis $n \ge 1$ (`main.tex:64`) explicitly and records `Nonempty ℬ` in the non-constant branch (implicit in the proof and assumed in Section 3, `main.tex:278`). The formalization uses the manuscript's auxiliary inequality $b_B(k) \le 2\sum_i |x_i(k)|$ (`main.tex:235`) via `coordCutGap_le_two_mul_sum_abs` (though the tighter constant $1$ also holds).
- **Corollary 3.2 (`main.tex:345-358`).** The manuscript leaves measurability of the limiting vector $M_\infty$ implicit; in `martingale_cubicFlatMap_energy_le`, almost-everywhere strong measurability is derived automatically from a.e. convergence on a probability space, together with integrability of the infinite jump sum.
- **Lemma 4.1 (`main.tex:385-396`).** `geom_endpoint_sq_dist_le_cesaro` requires only stationarity of the Markov chain (and independence of the geometric stopping time $S$ from the chain), without reversibility.
- **Coinciding points in Eq. (5.6) (`main.tex:577-579`).** Defining `modifiedPoint` uniformly covers the degenerate case where all $x_i$ coincide (via `realMedian a a a = a`), without needing a separate hypothesis.
- **Section 6 external citations (`main.tex:614-643`).** Corollary 6.2 in the manuscript invokes Ball (1992) and Mendel–Naor (2013, Corollary 1.13). Both statements (with the latter specialized to the dual Banach target `ellOneReal`) are proved directly in [`Extension.lean`](Papers/openai_math_332_metric_markov_cotype/Extension.lean) via spectral decomposition on finite-dimensional spans, vertex splitting, geometric Hahn–Banach separation, and Tychonoff compactness in the product topology on `ℕ → ℝ` (handling arbitrary, possibly non-separable real Hilbert spaces, and extending from $S = \emptyset$ by the zero map). Combining the Markov type two constant $M = 1$ with Theorem 1.2's $C = 12\sqrt{21}$ gives the explicit universal extension constant $K = 2 C \sqrt{\max(6, 3M^2)} = 72\sqrt{14}$.
- **Build.** From this package directory, run `lake exe cache get && lake build`.
