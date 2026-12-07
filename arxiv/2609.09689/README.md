# A Self-Contained Proof of the Portmanteau Theorem (`arXiv:2609.09689v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Benjamin Smith, *A Self-Contained Proof of the Portmanteau Theorem* (`arXiv:2609.09689v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem`s, zero open-conjecture hypotheses, and zero `sorry`s.

## Formalization Notes

The main theorem statement of Benjamin Smith, *A Self-Contained Proof of the Portmanteau Theorem* (`arXiv:2609.09689v1`, Section 2.1, `\begin{portmanteautheorem}`, `main.tex`, lines 61–74), together with all three preliminary theorems in Section 1 (`main.tex`, lines 41–55), holds unconditionally as stated. One proof step in Section 2.2 uses a one-dimensional interval complement identity when the theorem is stated for general $d$-dimensional random vectors:

1. **Section 2.2, Proof of the Portmanteau Theorem, step `(vii) => (i)` (`main.tex`, lines 158–162, `arXiv:2609.09689v1`)**:
   - **Compiled text**: While the Portmanteau Theorem is stated for random vectors $X_n$ and $X$ (`main.tex`, line 62), step `(vii) => (i)` fixes an arbitrary continuity point $x$ of $P(X \le x)$, sets $A = (x, +\infty)$, writes $P(X \in \partial A) = P(X = x) = 0$, and concludes $P(X_n \le x) \to P(X \le x)$ from `(vii)`.
   - **Mathematical note**: On the real line ($d = 1$), $\partial(x, +\infty) = \{x\}$, continuity of the cumulative distribution function at $x$ is equivalent to $P(X = x) = 0$, and $(-\infty, x] = (x, +\infty)^c$ gives $P(X_n \le x) = 1 - P(X_n > x) \to 1 - P(X > x) = P(X \le x)$; this argument is formalized verbatim in `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_real` (`Papers/arxiv_2609_09689/Portmanteau.lean`). In dimension $d \ge 2$, however, the complement of the lower orthant $\prod_{i=1}^d (-\infty, x_i]$ is not the strict upper orthant $A = \prod_{i=1}^d (x_i, +\infty)$, and continuity of the joint distribution function $t \mapsto P(X \le t)$ at $x$ (together with $P(X = x) = 0$) does not imply $P(X \in \partial A) = 0$.
   - **Lean counterexample on genuine carriers**: `Papers.arxiv_2609_09689.upperOrthant_frontier_discrepancy_dim_two` (`Papers/arxiv_2609_09689/Portmanteau.lean`) equips $(0, 1)$ with normalized Lebesgue probability measure `P_unif = volume.restrict (Ioo 0 1)` and defines the atomless planar random vector $X(\omega) = (0, 1 + \omega) \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) and $x = (0, 0)$. The joint cumulative distribution function `multivariateCdf (P_unif.map X)` vanishes identically on $\{t \in \mathbb{R}^2 : t_2 < 1\}$ and is therefore continuous at $x = (0, 0)$, with `P_unif.real {ω | X ω = x} = 0` and `P_unif.real {ω | X ω ∈ frontier (lowerOrthant x)} = 0`, yet for the strict upper orthant `upperOrthant x = {y | ∀ i, 0 < y i}` one has `P_unif.real {ω | X ω ∈ frontier (upperOrthant x)} = 1` and `P_unif.real {ω | X ω ∈ lowerOrthant x} = 0 ≠ 1 = 1 - P_unif.real {ω | X ω ∈ upperOrthant x}`.
   - **Resolution**: Applying condition `(vii)` directly to the closed lower orthant $A = \prod_{i=1}^d (-\infty, x_i]$ (`ProbabilityTheory.lowerOrthant x`) satisfies `P₀.real {ω | X ω ∈ frontier (lowerOrthant x)} = 0` at every continuity point $x$ of `multivariateCdf (P₀.map X)` (`ProbabilityTheory.measure_frontier_lowerOrthant_eq_zero_of_continuousAt_multivariateCdf`) and yields $P(X_n \le x) \to P(X \le x)$ directly in every dimension $d \ge 0$, proving `(vii) => (i)` unconditionally (`Papers.arxiv_2609_09689.portmanteau_vii_imp_i_randomVector`) via the multivariate Helly–Bray theorem.

## Source & Attribution

- **Title**: *A Self-Contained Proof of the Portmanteau Theorem*
- **Author**: Benjamin Smith (Department of Statistical Sciences, University of Toronto)
- **Source**: https://arxiv.org/abs/2609.09689v1 (formalized version: `arXiv:2609.09689v1`, submitted 2026-09-09; staged in `main.tex`)
- **Copyright**: Copyright © 2026 Benjamin Smith (retained under the source paper license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Provided without warranties of any kind pursuant to Section 5 ("Disclaimer of Warranties and Limitation of Liability") of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in [`Papers/arxiv_2609_09689.lean`](Papers/arxiv_2609_09689/) and [`Papers/arxiv_2609_09689/`](.), together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

- **Coverage**: All mathematical statements and proof steps in Section 1 ("Preliminaries", `main.tex` lines 38–56) and Section 2 ("The Portmanteau Theorem and Proof", `main.tex` lines 58–183) are formalized, including an unconditional proof of Skorokhod's representation theorem on Polish Borel spaces and on `ℝ`, the multivariate Helly–Bray weak convergence theorem on `EuclideanSpace ℝ (Fin d)`, the monotone and bounded convergence theorems, every directed implication of the cyclic proof in Figure 1, and the seven-statement Portmanteau equivalences for random vectors in `EuclideanSpace ℝ (Fin d)`, real random variables on `ℝ` (under both `TendstoInDistribution` and cumulative distribution function convergence at continuity points), and Polish metric spaces. Section 3 ("Discussion", `main.tex` lines 185–190) is historical and pedagogical prose with no formal theorems.
- **Statement & proof notes**: See `## Formalization Notes` for a formalization note on the one-dimensional upper-ray vs. higher-dimensional lower-orthant step `(vii) => (i)` (`main.tex`, lines 158–162).

## Section-to-Module Mapping

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`PaperLib/Probability/WeakConvergence/SkorokhodRepresentation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/WeakConvergence/SkorokhodRepresentation.lean) | Reusable weak-convergence foundation (Section 1, lines 41–43; Section 2.2, line 125) | `ProbabilityTheory.ae_tendsto_quantile_of_tendsto_probabilityMeasure`, `ProbabilityTheory.IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto`, `MeasureTheory.Measure.exists_null_frontier_partition_tree`, `MeasureTheory.ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto`, `MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto` |
| [`PaperLib/Probability/WeakConvergence/MultivariateCdf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/WeakConvergence/MultivariateCdf.lean) | Reusable multivariate CDF & Helly–Bray foundation (Section 2.1, line 62; Section 2.2, lines 158–162) | `ProbabilityTheory.lowerOrthant`, `ProbabilityTheory.upperOrthant`, `ProbabilityTheory.multivariateCdf`, `ProbabilityTheory.measure_frontier_lowerOrthant_eq_zero_of_continuousAt_multivariateCdf`, `ProbabilityTheory.measureReal_orthantBox_eq_sum_multivariateCdf`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_multivariateCdf`, `MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_multivariateCdf` |
| [`Preliminaries.lean`](Papers/arxiv_2609_09689/Preliminaries.lean) | Section 1 ("Preliminaries", lines 38–56) | `Papers.arxiv_2609_09689.skorokhod_representation_isCdf`, `Papers.arxiv_2609_09689.skorokhod_representation_multivariateCdf`, `Papers.arxiv_2609_09689.skorokhod_representation_tendstoInDistribution`, `Papers.arxiv_2609_09689.monotone_convergence_lintegral_ofReal`, `Papers.arxiv_2609_09689.monotone_convergence_integral`, `Papers.arxiv_2609_09689.bounded_convergence_integral` |
| [`Portmanteau.lean`](Papers/arxiv_2609_09689/Portmanteau.lean) | Section 2 ("The Portmanteau Theorem and Proof", lines 58–183) | `Papers.arxiv_2609_09689.openSetLipApprox`, `Papers.arxiv_2609_09689.portmanteau_i_imp_ii`, `Papers.arxiv_2609_09689.portmanteau_ii_imp_iii`, `Papers.arxiv_2609_09689.portmanteau_iii_imp_v`, `Papers.arxiv_2609_09689.portmanteau_v_imp_vi`, `Papers.arxiv_2609_09689.portmanteau_v_and_vi_imp_vii`, `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_real`, `Papers.arxiv_2609_09689.portmanteau_vii_imp_i_randomVector`, `Papers.arxiv_2609_09689.portmanteau_ii_imp_iv`, `Papers.arxiv_2609_09689.portmanteau_iv_imp_ii`, `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector`, `Papers.arxiv_2609_09689.portmanteau_tfae_randomVector_cdf`, `Papers.arxiv_2609_09689.portmanteau_tfae_real`, `Papers.arxiv_2609_09689.portmanteau_tfae_polish`, `Papers.arxiv_2609_09689.upperOrthant_frontier_discrepancy_dim_two`, `Papers.arxiv_2609_09689.portmanteau_randomVector_convergent_witness` |
| [`Papers/arxiv_2609_09689.lean`](Papers/arxiv_2609_09689/) | Paper umbrella (`arXiv:2609.09689v1`) | Re-exports `Preliminaries` and `Portmanteau` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Probability.WeakConvergence 'Papers.arxiv_2609_09689'
lake exe runLinter --no-build PaperLib.Probability.WeakConvergence 'Papers.arxiv_2609_09689'
lake exe module-system PaperLib
lake exe axioms --module PaperLib.Probability.WeakConvergence
lake exe axioms --module 'Papers.arxiv_2609_09689'
```
