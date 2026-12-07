# Formalization of `arXiv:2604.25535v2` — Sparse-Profile SK Free Energy & High-Temperature AMP

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Walid Hachem, *"The SK model with a sparse variance profile: free energy and AMP-based magnetization estimation at high temperature"* (`arXiv:2604.25535v2`, compiled source `arxiv.tex`, 2,495 compiled lines), placed strictly inside `namespace Papers.arxiv_2604_25535`.

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the formalization of Walid Hachem, *"The SK model with a sparse variance profile: free energy and AMP-based magnetization estimation at high temperature"* (`arXiv:2604.25535v2`, `arxiv.tex`).

### 1. Omitted Square in Displayed Equation (18) (`arxiv.tex`, lines 1215–1218)

- **Compiled Location**: `arXiv:2604.25535v2`, Section 2.3, Equation (18) (`arxiv.tex`, lines 1215–1218).
- **Note**: Displayed Equation (18) defines the polynomial state-evolution sequence $(\check{q}^l)_{l \in \mathbb{N}} \subset \mathbb{R}_+^n$ by
  $$\check{q}^0 = 0, \qquad \check{q}^{l+1} = t S \mathbb{E} f(\widecheck{X}^l),$$
  omitting the square exponent on $f(\widecheck{X}^l)$. The proofs immediately following in Lemma 10 (`arxiv.tex`, lines 1255, 1257) and Proposition 13 (`arxiv.tex`, line 1472) use the squared variance recursion $\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$.
- **Counterexample**: Theorem `cqIterUnsquaredLiteral_counterexample` in `Papers/arxiv_2604_25535/PolyApprox.lean` instantiates all standing assumptions of Lemma 10 on the $2 \times 2$ variance profile
  $$S = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad t = \frac{1}{2}\ \bigl(t \lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert = \tfrac{1}{4} < \log 2\bigr), \qquad h = -1, \qquad e = 10^{-4}\ \bigl(\sqrt{e} \le \tfrac{1 - \log 2}{10}\bigr),$$
  and proves under standard Lean axioms that for **every** polynomial $p$ satisfying $p(0) = \mathrm{Tanh}(0)$, the literal unsquared iterate `cqIterUnsquaredLiteral t S p 1 0` is strictly negative (violating $\mathbb{R}_+^n$ membership) and violates $\|\check{q}^1 - q^1\|_\infty \le 10 \sqrt{e}$.
- **Resolution in Formalization**: `cqIterStep` and `cqIter` in `Papers/arxiv_2604_25535/Algorithms.lean` implement $\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$, under which Lemma 10 (`lemma_qcq`), Proposition 13 (`prop_AMP1`), and all downstream theorems hold.

### 2. Unbounded Mean-Subtraction Step in the Proof of Lemma 17 (`arxiv.tex`, lines 2013–2023)

- **Compiled Location**: `arXiv:2604.25535v2`, Section 2.3, Proof of Lemma 17 (`arxiv.tex`, lines 2013–2023).
- **Note**: In the second inductive estimate of Lemma 17, the proof writes
  $$\|p_c(z^{l+1}) - \mathrm{Tanh}(x^{l+1})\|_n \mathbf{1}_{\mathcal{E}} \le \|p_c(z^{l+1}) - \mathbb{E} p_c(\widecheck{X}^{l+1})\|_n + \|\mathrm{Tanh}(z^{l+1}) - \mathbb{E} \mathrm{Tanh}(\widecheck{X}^{l+1})\|_n + \|\mathbb{E} p_c(\widecheck{X}^{l+1}) - \mathbb{E} \mathrm{Tanh}(\widecheck{X}^{l+1})\|_n + \|z^{l+1} - x^{l+1}\|_n \mathbf{1}_{\mathcal{E}}$$
  and infers $\limsup_n \mathbb{E}\|p_c(z^{l+1}) - \mathbb{E} p_c(\widecheck{X}^{l+1})\|_n^2 \mathbf{1}_{\mathcal{E}} \le \delta(c)$ with $\delta(c) \to 0$ as $c \to 0^+$. Subtracting the deterministic expectation $\mathbb{E} p_c(\widecheck{X}^{l+1})$ leaves the non-vanishing fluctuation variance $\frac{1}{n} \sum_i \mathrm{Var}(p_c(\widecheck{X}^{l+1}_i)) \to \frac{1}{n} \sum_i \mathrm{Var}(\mathrm{Tanh}(\sqrt{q^{l+1}_i}\xi)) > 0$ whenever $q^{l+1} \ne 0$, which stays bounded away from zero as $c \to 0^+$ (even on the high-probability spectral-norm event $\mathcal{E}$). Note that the **statement** of Lemma 17 itself only bounds $\|p_c(z^{l+1}) - \mathrm{Tanh}(x^{l+1})\|_n \mathbf{1}_{\mathcal{E}}$ and remains valid.
- **Counterexample**: Theorem `lemma17_meanSubtraction_counterexample` in `Papers/arxiv_2604_25535/AmpConvergence.lean` constructs the uniform SK variance profile `uniformSKProfile` ($s^{(n)}_{ij} = 1/(2(n-1))$ for $i \ne j$, $K_n = n$, $t = 1/2$, $h = 1$, $l = 0$), verifies Assumptions 2 and 3, $K_n \ge \log n$, and $\mathbb{P}(\mathcal{E}) \to 1$ for all $C_W$ above the spectral-norm threshold, and proves that for every function $\delta : \mathbb{R} \to \mathbb{R}$ with $\delta(c) \to 0$ as $c \to 0^+$, there exists $c > 0$ (satisfying $\sqrt{c} \le (1 - \log 2)/10$) and an approximating polynomial $p$ satisfying the Lemma 9 conditions such that $\limsup_n \mathbb{E}[\|p(z^1) - \mathbb{E} p(\widecheck{X}^1)\|_n^2 \mathbf{1}_{\mathcal{E}}] > \delta(c)$.
- **Resolution in Formalization**: `lemma_z_x_of_approx` and `lemma_z_x` in `Papers/arxiv_2604_25535/AmpRecurrence.lean` prove Lemma 17 directly by bounding $\|p_c(z^{l+1}) - \mathrm{Tanh}(z^{l+1})\|_n^2$ via `lemma_tx_cx_of_approx_cavity` (from `PathPolyApprox.lean`) on the inductive bound $\limsup_n \mathbb{E}[\|z^{l+1} - x^{l+1}\|_n^2 \mathbf{1}_{\mathcal{E}}] \le \delta(c)$ together with Proposition 16 and the triangle inequality, avoiding the mean-subtraction step.

### 3. Zero-Diagonal Edge Case at $n = 1$ in Corollaries 3 and 4 (`arxiv.tex`, lines 371–398)

- **Compiled Location**: `arXiv:2604.25535v2`, Section 1, Corollary 3 (`arxiv.tex`, lines 371–383) and Corollary 4 (`arxiv.tex`, lines 391–398).
- **Note**: Under the standing model convention (`arxiv.tex`, lines 223–225), every variance-profile matrix $S^{(n)}$ has a zero diagonal. At $n = 1$, a $1 \times 1$ zero-diagonal matrix is identically $0$ and therefore cannot be doubly stochastic (its row sum is $0 \neq 1$), whereas Corollary 3 states "Assume that $S^{(n)}$ is a doubly stochastic matrix." Similarly, in Corollary 4, $\mathrm{supp}(\psi^{(n)}) \subseteq \{1, \ldots, K_n\}$ forces $\psi^{(n)}(0) = 0$; hence at $n = 1$ (and whenever $K_n < 1$), $\sum_{i=0}^{n-1} \psi^{(n)}(i) = 0 \neq 1/2$.
- **Lean Verification**: `not_mem_doublyStochastic_one_of_isVarianceProfile` in `Papers/arxiv_2604_25535/FreeEnergyTheorem.lean` proves that every $1 \times 1$ `IsVarianceProfile` matrix is $0$ and does not belong to `doublyStochastic ℝ (Fin 1)`. `banded_sum_one_eq_zero` in `Papers/arxiv_2604_25535/FreeEnergy.lean` proves that $\sum_{k \in \mathrm{Fin}\,n} \psi^{(n)}(k) = 0 \neq 1/2$ at $n = 1$ and whenever $K_n < 1$.
- **Resolution in Formalization**: `corollary_bisto` (`FreeEnergyTheorem.lean`) assumes `∀ n : ℕ, 2 ≤ n → S n ∈ doublyStochastic ℝ (Fin n)` (preserving $\boldsymbol{C}_{\mathrm{row}} = 1$, so Assumption 2 reads $t < \log 2$), and `corollary_band` (`FreeEnergy.lean`) assumes `∀ᶠ n in atTop, ∑ k : Fin n, ψ n k.1 = 1 / 2` (since $K_n \to \infty$ ensures $K_n \ge 1$ eventually). Both preserve the exact asymptotic limits without vacuous $n = 1$ hypotheses.

### 4. Finite-$n$ Cardinality Guard in Proposition 13 (`arxiv.tex`, lines 1170–1171, 1331–1342)

- **Compiled Location**: `arXiv:2604.25535v2`, Section 2.3, Proposition 13 (`arxiv.tex`, lines 1170–1171 and 1331–1342).
- **Note**: Proposition 13 considers cavity sets $A^{(n)}_l \subset [n]$ of cardinality $|A^{(n)}_l| = k - l$, which requires $n \ge k - l$ when $l < k$.
- **Resolution in Formalization**: `prop_AMP1` (`Papers/arxiv_2604_25535/PathStateEvolution.lean`) assumes `∀ᶠ n in atTop, (A n).card = k - l`, avoiding finite-$n$ vacuity at $n < k - l$ while preserving the full asymptotic $n \to \infty$ statement.

### Minor Typographical Notes

This benign notation slip in `arXiv:2604.25535v2` does not affect mathematical validity and is handled directly in the corresponding proof:
- **`arxiv.tex`, line 714**: `arxiv.tex` prints $\sigma^2 \sigma^2$ in $R_{12} = tS(\sigma^2\sigma^2)$ where $\sigma^1 \sigma^2$ is intended (consistent with lines 735–736 and 948–958, where the `v2` revision already corrected the Guerra interpolation cross-term formulas for $U(\sigma^1, \sigma^2)$ and $\varphi'(u)$).

## Source & Attribution

- **Title**: *The SK model with a sparse variance profile: free energy and AMP-based magnetization estimation at high temperature*
- **Author(s)**: Walid Hachem
- **Copyright**: Copyright © 2026 Walid Hachem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25535 (`arXiv:2604.25535v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Covered Results**: All 17 numbered results (Lemma 1, Theorem 2, Corollaries 3–4, Theorem 5, Lemmas 6–12, Proposition 13, Lemmas 14–15, Proposition 16 including its uniform polynomial-AMP moment bound, and Lemma 17) together with Assumptions 1–3 of `arXiv:2604.25535v2`, plus explicit joint non-vacuity witnesses on sparse circulant and sparse banded Toeplitz variance profiles (`jointWitness_sparseCirculant`, `jointWitness_sparseBandedToeplitz`). Prose Remarks 1–2 (`arxiv.tex`, lines 2076–2094) discuss non-Gaussian universality and the $K_n \ge \log n$ assumption informally and contain no formal claims.
- **Canonical Carriers**: Built directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `PaperLib.Probability.StatisticalMechanics.IsingModel` (`isingSpin`, `isingHamiltonian`, `isingPartition`, `isingGibbsMeasure`, `isingExpect`, `isingSpinCov`), `PaperLib.Probability.RandomMatrix.InhomogeneousGaussianConcentration` (`inhomogeneousRowStd`, `inhomogeneousMaxEntry`), `PaperLib.Probability.RandomMatrix.InhomogeneousGaussianNorm` (`bandeira_vanHandel_opNorm_tail_of_strictUpper`), `TauCeti.Analysis.Matrix.L2OpNorm`, and `TauCeti.Probability.Distributions.Gaussian.{Affine, Moments, IntegrationByParts, PolynomialMemLp}`.
- **Source Discrepancies**: Two formal discrepancies in `arXiv:2604.25535v2`—the omitted square in displayed Equation (18) and an invalid mean-subtraction inequality in the proof of Lemma 17—and the $n = 1$ zero-diagonal edge case in Corollaries 3–4 are documented with compiling genuine-carrier counterexamples/verifications in `## Formalization Notes`.

## Result Correspondence

| Paper Item (`arxiv.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Model norms, profiles, Assumptions 1–3 | `skTanh`, `rowSumNorm`, `spectralNorm`, `normN`, `IsVarianceProfile`, `SatisfiesAssK`, `SatisfiesAssHT`, `SatisfiesAssCard` | `Defs.lean` |
| SK ensemble, Gibbs measure, free energy, overlap map, AMP (Equations (1), (2), (5)) | `IsSKMatrix`, `IsSKMatrixSeq`, `skHamiltonian`, `skGibbsMeasure`, `skFreeEnergy`, `skMagnetization`, `skSpinCov`, `skOverlapFun`, `qIter`, `asympFreeEnergy`, `bistoFreeEnergy`, `ampXIter` | `Model.lean` |
| **Lemma 1** | `overlapSol`, `existsUnique_isOverlapSolution`, `tendsto_qIter_overlapSol`, `iSup_norm_overlapSol_lt_log_two`, `lemma_q`, `scalarOverlapSol` | `OverlapFixedPoint.lean` |
| Intermediate cavity/NB/poly recursions & $\mathrm{PL}$ | `zeroRowsCols`, `cavityMag`, `yIter`, `txIter`, `cxIter`, `czCavityIter`, `czIter`, `ampZIter`, `cqIter`, `IsPseudoLipschitz` | `Algorithms.lean` |
| **Lemma 6** | `lemma_var_cavity`, `lemma_var`, `lemma_var_sk` | `PreTapCavity.lean` |
| **Lemma 7** (Part 2, removal bound) | `lemma_preTAP_remove_cavity`, `lemma_preTAP_remove` | `PreTapRemoval.lean` |
| **Lemma 7** (Part 1, Equation (13)) | `lemma_preTAP_cavity`, `lemma_preTAP`, `lemma_preTAP_reduced` | `PreTapBounds.lean` |
| **Lemma 8** | `replicaOverlap`, `r12_step1_var_bound`, `r12_canonical_one_site_expect`, `r12_two_site_p_remove_bound`, `r12_step3_p_sub_q_bound`, `lemma_R12` | `ReplicaOverlap.lean`, `FreeEnergyTwoSite.lean`, `FreeEnergyOverlap.lean` |
| **Theorem 2** | `theorem_freeEnergy` | `FreeEnergyTheorem.lean` |
| **Corollary 3** (Equation (3)) | `cRow_eq_one_of_doublyStochastic`, `asympFreeEnergy_eq_bistoFreeEnergy`, `not_mem_doublyStochastic_one_of_isVarianceProfile`, `corollary_bisto` | `FreeEnergyTheorem.lean` |
| **Corollary 4** | `banded_sum_one_eq_zero`, `corollary_band` | `FreeEnergy.lean` |
| **Lemma 9** & **Lemma 10** (Equation (18)) | `lemma_approx`, `lemma_qcq`, `cqIterUnsquaredLiteral_counterexample` | `PolyApprox.lean` |
| **Lemma 11** & **Lemma 12** | `lemma_v_m_cavity`, `lemma_v_m`, `lemma_u_v_cavity`, `lemma_u_v` | `PathCavityBounds.lean` |
| **Proposition 13** (Equations (19)–(20)) | `prop_AMP1_moment`, `prop_AMP1_weighted`, `prop_AMP1` | `PathRowLaws.lean`, `PathStateEvolution.lean` |
| **Lemma 14** | `lemma_tx_cx_of_approx_cavity`, `lemma_tx_cx` | `PathPolyApprox.lean` |
| **Lemma 15** | `lemma_cA` | `TreeCombinatorics.lean` |
| **Proposition 16** & uniform polynomial-AMP moment bound | `prop_indep_amp`, `bddAbove_integral_abs_ampZIter_rpow` | `TreeCombinatorics.lean` |
| Hachem 2024 Lemma 21 (diagonal Hadamard concentration) | `hadamard_diag_cavity_fourth_le`, `tendsto_sup_hadamardSq_sub_pow_four` | `AmpCavityProximity.lean`, `HadamardOnsager.lean` |
| **Lemma 17** | `lemma_z_x_of_approx`, `lemma_z_x` | `AmpRecurrence.lean` |
| **Theorem 5** | `tendsto_spectralNorm_tail_of_assCard`, `lemma17_meanSubtraction_counterexample`, `theorem_amp` | `AmpConvergence.lean` |
| Joint intended-domain witnesses ($K_n \ll n$, $t = 1/2$, $h = 1/2$) | `jointWitness_sparseCirculant`, `jointWitness_sparseBandedToeplitz` | `JointExamples.lean` |

## Module Structure

All modules live under `Papers/arxiv_2604_25535/` (built as `Papers_arxiv_2604_25535`):
- `Defs.lean`, `Model.lean`, `OverlapFixedPoint.lean`, `Algorithms.lean`: base model definitions, Gibbs setup, Lemma 1 contraction theory, and auxiliary algorithms.
- `InterpolatedCavity.lean`, `PreTapCavity.lean`, `PreTapRemoval.lean`, `PreTapBounds.lean`: Guerra-interpolated cavity calculus, Lemma 6, and Lemma 7.
- `ReplicaOverlap.lean`, `FreeEnergyTwoSite.lean`, `FreeEnergyOverlap.lean`, `FreeEnergyGuerra.lean`, `FreeEnergyTheorem.lean`, `FreeEnergy.lean`: Lemma 8, Theorem 2, Corollary 3, and Corollary 4.
- `PolyApprox.lean`, `PathRowLaws.lean`, `PathStateEvolution.lean`, `PathPolyApprox.lean`, `PathCavityBounds.lean`: pseudo-Lipschitz API, Lemmas 9–12, Proposition 13, and Lemma 14.
- `PlantedTrees.lean`, `TreeExpansionOps.lean`, `BacktrackingExpansion.lean`, `TreeCombinatorics.lean`: planted/non-backtracking/backtracking tree expansions, Lemma 15, Proposition 16, and moment bounds.
- `AmpCavityProximity.lean`, `HadamardOnsager.lean`, `AmpOnsagerPrep.lean`, `AmpRecurrenceStep.lean`, `AmpRecurrence.lean`, `AmpConvergence.lean`, `JointExamples.lean`: Hadamard concentration, Onsager step, Lemma 17, Theorem 5, and sparse profile witnesses.

## Building

```bash
lake build
```
