# Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Josef Dick (UNSW Sydney)
- **Title:** *Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy*
- **Source:** [`arXiv:2607.23571v3`](https://arxiv.org/abs/2607.23571) (`https://arxiv.org/abs/2607.23571`, `Inverse_Star_Disc.tex`); *Journal of Complexity*, DOI: `10.1016/j.jco.2026.102098`

## Formalization Notes

**Paper:** Josef Dick, *"Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy"*, `arXiv:2607.23571v3` (*Journal of Complexity*, DOI: `10.1016/j.jco.2026.102098`).

None.

## Source & Attribution

- **Title**: *Optimal Polynomial Tractability Exponents for the Inverse Star Discrepancy*
- **Author(s)**: Josef Dick
- **Copyright**: Copyright © 2026 Josef Dick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23571 (`arXiv:2607.23571v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the complete mathematical content of `arXiv:2607.23571v3` unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero unproven conjecture hypotheses.

In addition to all definitions, lemmas, main theorems, and formalizable mathematical remarks of the paper, the cited background estimates used in the proofs of Theorem 1.2 and Remarks 1.3–1.5 — namely the Heinrich–Novak–Wasilkowski–Woźniakowski upper bound $n^*(d, \varepsilon) \le C_{\mathrm{H}} d \varepsilon^{-2}$, the Hinrichs–Steinerberger linear lower bound $n^*(d, \varepsilon) \ge c_{\mathrm{H}} d \varepsilon^{-1}$, and the fixed-dimension Hammersley low-discrepancy upper bound $n^*(d, \varepsilon) \le C'_d \varepsilon^{-1}(1 + \log \varepsilon^{-1})^{d-1}$ — are proved unconditionally in `PaperLib/NumberTheory/BracketingCover/InverseBounds.lean` (built on `PaperLib/Probability/EmpiricalProcess/AnchoredBox.lean` and `PaperLib/NumberTheory/Discrepancy/Hammersley.lean`). Consequently, the main tractability theorem

```lean
theorem Papers.arxiv_2607_23571.optimal_polynomial_tractability_exponents :
    invStarAccuracyExponent = 2 ∧ invStarDimensionExponent = 1
```

carries zero hypotheses.

## Mathematical Overview

For $d \in \mathbb{N}$ and an $N$-point configuration $P = (x_1, \dots, x_N)$ in the half-open unit cube $[0, 1)^d$ (`MeasureTheory.unitCube d`), the normalized star discrepancy (`NumberTheory.BracketingCover.starDiscrepancy`), minimal star discrepancy (`NumberTheory.BracketingCover.minStarDiscrepancy`), and `ℕ∞`-valued inverse star discrepancy (`NumberTheory.BracketingCover.invStarDiscrepancy`) are

$$
D_N^*(P) = \sup_{y \in [0, 1]^d} \left|\frac{1}{N}\sum_{n=1}^N \mathbf{1}_{[0, y)}(x_n) - \mathrm{vol}([0, y))\right|, \qquad
D^*(N, d) = \inf_{P \subset [0, 1)^d,\, |P| = N} D_N^*(P),
$$

$$
n^*(d, \varepsilon) = \inf\{N \in \mathbb{N} : D^*(N, d) \le \varepsilon\}.
$$

To establish that no uniform polynomial upper bound $n^*(d, \varepsilon) \le C d^q \varepsilon^{-p}$ can hold with $p < 2$, Dick constructs the centered, unit-$L_2([0, 1))$ step function

$$
h(t) = \frac{3\mathbf{1}_{[0, 1/3)}(t) - 1}{\sqrt{2}}
$$

and the family of $m$-fold coordinate-subset tensor products $\phi_S(x) = \prod_{j \in S} h(x_j)$ indexed by $\mathcal{F}_m = \{S \subseteq \{0, \dots, d - 1\} : |S| = m\}$ of cardinality $M = \binom{d}{m}$. Because products of coordinate indicators $\mathbf{1}_{[0, 1/3)}(x_j)$ coincide on $[0, 1)^d$ with indicators of anchored boxes $[0, y(U))$, the integration error of $\phi_S^2$ and $\phi_S \phi_T$ ($S \ne T$) is controlled by $2^m D_N^*(P)$ and $8^m D_N^*(P)$, respectively. Applying the spectral trace–rank inequality $(\mathrm{tr}\,G)^2 \le \mathrm{rank}(G)\,\mathrm{tr}(G^2)$ to the positive semidefinite empirical Gram matrix $G_{S, T} = \frac{1}{N}\sum_{n=1}^N \phi_S(x_n)\phi_T(x_n)$ of rank at most $N$ yields

$$
N \ge \frac{M}{9 + 4 M \cdot 64^m D_N^*(P)^2}
$$

whenever $D_N^*(P) \le 2^{-m-1}$. Choosing $m > 2/\alpha$ on any polynomial strip $A \varepsilon^{-\alpha} \le d \le B \varepsilon^{-\alpha}$ ($0 < \alpha < 1$) gives $n^*(d, \varepsilon) \ge \frac{1}{8 B \cdot 64^m} d \varepsilon^{-(2 - \alpha)} \asymp \varepsilon^{-2}$, forcing $p^* = 2$ alongside $q^* = 1$.

## Module Structure

- **`Papers/arxiv_2607_23571.lean`**: Top-level umbrella module re-exporting all four paper modules.
- **`Papers/arxiv_2607_23571/TensorStepFunctions.lean`**: Anchored-box discrepancy transfer lemma, one-dimensional step function $h$, corner-monomial identity on $[0, 1)^d$ (plus sharpness counterexample outside $[0, 1)^2$), $m$-fold tensor step functions $\phi_S$, continuous Gram-matrix orthonormality, and diagonal/off-diagonal empirical inner-product error bounds.
- **`Papers/arxiv_2607_23571/TractabilityDefs.lean`**: Uniform polynomial upper-bound predicate `HasUniformPolyInvDiscrepancyBound`, admissible accuracy and dimension exponent sets, optimal exponents $p^*$ and $q^*$, unconditional proof that $q^* = 1$, and fixed-dimensional $o(\varepsilon^{-2})$ asymptotics from Hammersley point sets.
- **`Papers/arxiv_2607_23571/GramMatrixBound.lean`**: Spectral trace–rank inequality for positive semidefinite matrices, empirical Gram matrix $G$ over $m$-element coordinate subsets, unsimplified trace/rank bounds and fixed-$(d, m)$ full-rank recovery, Lemma 2.2, Theorem 1.1 (with explicit constants $C_m$ and $\varepsilon_{\alpha, A, m}$), and a concrete joint witness at $(\alpha, A, B, m) = (1/2, 1, 2, 5)$.
- **`Papers/arxiv_2607_23571/OptimalTractability.lean`**: Refutation of uniform polynomial bounds for $p < 2$, exact tractability region $[2, \infty) \times [1, \infty)$, unconditional proof of Theorem 1.2 ($p^* = 2$ and $q^* = 1$), polynomial-strip sandwich bounds (Remark 1.3), and quantitative regime comparisons between the Gram-matrix and Hinrichs lower bounds (Remark 1.5).

## Source-to-Lean Correspondence

All paper-specific declarations below reside in `namespace Papers.arxiv_2607_23571`.

| Manuscript item (`Inverse_Star_Disc.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 definitions: $[0, y)$, $D_N^*(P)$, $D^*(N, d)$, $n^*(d, \varepsilon)$ | `PaperLib.NumberTheory.BracketingCover.Discrepancy`, `InverseBounds` | `anchoredBox`, `starDiscrepancy`, `minStarDiscrepancy`, `minStarDiscrepancy_eq_sInf_unitCube`, `invStarDiscrepancy` |
| Section 1, Eq. (1): HNWW upper bound $n^*(d, \varepsilon) \le C_{\mathrm{H}} d \varepsilon^{-2}$ | `InverseBounds`, `TractabilityDefs` | `exists_invStarDiscrepancy_le_mul_dim_div_sq`, `hasUniformPolyInvDiscrepancyBound_two_one` |
| Section 1, Eq. (2): Hinrichs lower bound $n^*(d, \varepsilon) \ge c_{\mathrm{H}} d \varepsilon^{-1}$ | `InverseBounds` | `exists_mul_dim_div_le_invStarDiscrepancy_toNat`, `exists_mul_dim_div_le_invStarDiscrepancy` |
| Section 1, Theorem 1.1 and Eqs. (3)–(5) | `GramMatrixBound` | `polyStripConst`, `polyStripThreshold`, `invStarDiscrepancy_polyStrip_lower_bound`, `invStarDiscrepancy_polyStrip_ceil_lower_bound`, `exists_invStarDiscrepancy_polyStrip_lower_bound`, `exists_concrete_polyStrip_witness` |
| Section 1, Eq. (6) and definitions of $p^*$ and $q^*$ | `TractabilityDefs` | `HasUniformPolyInvDiscrepancyBound`, `admissibleAccuracyExponents`, `invStarAccuracyExponent`, `admissibleDimensionExponents`, `invStarDimensionExponent` |
| Section 1, Theorem 1.2 ($p^* = 2$ and $q^* = 1$; proved in Section 3) | `TractabilityDefs`, `OptimalTractability` | `not_hasUniformPolyInvDiscrepancyBound_of_lt_one`, `invStarDimensionExponent_eq_one`, `not_hasUniformPolyInvDiscrepancyBound_of_lt_two`, `hasUniformPolyInvDiscrepancyBound_iff_ge`, `invStarAccuracyExponent_eq_two`, `optimal_polynomial_tractability_exponents` |
| Section 1, Remark 1.3: polynomial-strip sandwich bounds | `OptimalTractability` | `exists_invStarDiscrepancy_polyStrip_sandwich` |
| Section 1, Remark 1.4: fixed-dimensional $o(\varepsilon^{-2})$ obstruction | `InverseBounds`, `TractabilityDefs` | `exists_invStarDiscrepancy_le_mul_inv_mul_log_pow`, `tendsto_invStarDiscrepancy_div_inv_sq_nhdsWithin_zero`, `isLittleO_invStarDiscrepancy_inv_sq`, `not_exists_fixed_dim_inv_sq_lower_bound`, `not_exists_pointwise_dim_mul_inv_sq_lower_bound` |
| Section 1, Remark 1.5: comparison of Gram-matrix and Hinrichs bounds | `OptimalTractability` | `exists_polyStrip_gram_gt_hinrichs_scale`, `exists_highDim_hinrichs_gt_inv_sq_scale`, `exists_fixedDim_not_in_polyStrip_and_hinrichs_lower` |
| Section 2, Lemma 2.1: anchored-box discrepancy transfer | `TensorStepFunctions` | `abs_empiricalMean_sub_setIntegral_anchoredBox_le`, `abs_empiricalMean_sub_setIntegral_anchoredBox_fintype_le` |
| Section 2, Eq. (7): properties of $h$ and corner-monomial identity | `TensorStepFunctions` | `thirdIndicator`, `centredThirdStep`, `setIntegral_centredThirdStep_Ico`, `setIntegral_centredThirdStep_sq_Ico`, `centredThirdStep_sq`, `thirdBoxCorner`, `prod_thirdIndicator_eq_indicator_anchoredBox` |
| Section 2, Lemma 2.2 and Eqs. (8)–(12) | `TensorStepFunctions`, `GramMatrixBound` | `abs_empiricalMean_tensorThirdStep_sq_sub_one_le`, `abs_empiricalMean_tensorThirdStep_mul_le`, `trace_sq_le_rank_mul_trace_mul_self`, `empiricalStepGramMatrix`, `rank_empiricalStepGramMatrix_le`, `gram_matrix_card_lower_bound`, `choose_polyStrip_lower_bound` |
| Section 2, Remark 2.3: continuous Gram matrix, unsimplified rank lower bound, and full-rank recovery | `TensorStepFunctions`, `GramMatrixBound` | `setIntegral_tensorThirdStep_mul_unitCube`, `trace_empiricalStepGramMatrix_ge`, `trace_sq_empiricalStepGramMatrix_le_unsimplified`, `rank_empiricalStepGramMatrix_ge_unsimplified`, `exists_delta_rank_empiricalStepGramMatrix_eq_choose` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2607_23571
```
