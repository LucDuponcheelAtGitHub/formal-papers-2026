# Formalization of *The norm of the Hilbert matrix operator on Bergman spaces* (`arXiv:2601.13672v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Guanlong Bao, Liu Tian, and Hasi Wulan, *"The norm of the Hilbert matrix operator on Bergman spaces"* (`arXiv:2601.13672v1`, `BTW2026arXiv.tex`), verifying Karapetrović's conjecture $\|\mathcal{H}\|_{A_\alpha^p(\mathbb{D})} = \pi / \sin((\alpha + 2)\pi / p)$ on both the $\alpha(p)$-band and $p(\alpha)$-curve regions of the paper under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified during formal verification of Guanlong Bao, Liu Tian, and Hasi Wulan, *"The norm of the Hilbert matrix operator on Bergman spaces"* (`arXiv:2601.13672v1`, `BTW2026arXiv.tex`).

### 1. Missing lower bound $p > 1/2$ in Remark 1, Proposition 2.1, and Theorem 4.1

* **Compiled source locations (`arXiv:2601.13672v1`, `BTW2026arXiv.tex`)**:
  - Introduction standing domain assumption (lines 193–197, Eq. (1.2)).
  - Proposition 2.1 (Eq. (2.1), lines 209–220).
  - Remark 1 (Eq. (2.2), lines 223–233).
  - Theorem 4.1 (lines 662–671).
* **Note**:
  The paper states that whenever $\alpha_{\mathrm{up}}(p)$ appears, it assumes only
  $$6 p^2 - 11 p + 4 \ge 0 \quad \text{and} \quad p \neq \frac{1}{3},$$
  and Remark 1 asserts that Eq. (1.2), i.e., $0 \le \alpha \le \alpha_{\mathrm{up}}(p)$, implies $p > 0$ and consequently $\alpha_{\mathrm{up}}(p) < p - 2$, hence $p > \alpha + 2$. Because $6 p^2 - 11 p + 4 = (2p - 1)(3p - 4)$, the stated conditions permit $p \in (0, 1/2] \setminus \{1/3\}$. While $0 \le \alpha_{\mathrm{up}}(p)$ does imply $p > 0$ (`pos_of_zero_le_alphaUp`), the inequality $\alpha_{\mathrm{up}}(p) < p - 2$ (and $p > \alpha + 2$) fails on $(0, 1/2] \setminus \{1/3\}$.
* **Verified counterexamples** (`Papers/arxiv_2601_13672/Curves.lean`):
  1. `errata_remark1_counterexample_one_half` ($p = 1/2$, $\alpha = 0$): satisfies $0 < p$, $6 p^2 - 11 p + 4 = 0 \ge 0$, $p \neq 1/3$, and $\max\{\alpha_{\mathrm{low}}(p), 0\} = 0 \le \alpha \le \alpha_{\mathrm{up}}(p) = 0$, yet $\alpha + 2 = 2 \not< 1/2$ and $\alpha_{\mathrm{up}}(1/2) = 0 \not< -3/2 = p - 2$.
  2. `errata_remark1_counterexample_four_elevenths` ($p = 4/11$, $\alpha = 0$): satisfies $0 < p$, $6 p^2 - 11 p + 4 = 96/121 > 0$, $p \neq 1/3$, and $\max\{\alpha_{\mathrm{low}}(4/11), 0\} \le 0 \le \alpha_{\mathrm{up}}(4/11)$, yet $\alpha + 2 = 2 \not< 4/11$, $\alpha_{\mathrm{up}}(4/11) \not< 4/11 - 2$, and the claimed norm formula evaluates to $\pi / \sin((0 + 2)\pi / (4/11)) = -\pi < 0$.
* **Formalization**:
  Under $0 < p$, $6 p^2 - 11 p + 4 \ge 0$, and $p \neq 1/3$, `alphaUp_lt_sub_two_iff` proves that $\alpha_{\mathrm{up}}(p) < p - 2$ holds if and only if $p > 1/2$ (which under $6 p^2 - 11 p + 4 \ge 0$ forces $p \ge 4/3$, proved in `four_thirds_le_of_half_lt`, giving $\alpha + 2 < p$ via `add_two_lt_of_le_alphaUp`). Accordingly, `norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp` (Proposition 2.1) and `norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp` (Theorem 4.1) include the repaired standing hypothesis `1 / 2 < p` (with `[Fact (1 ≤ p)]` already satisfied automatically since $p \ge 4/3$).

## Source & Attribution

- **Title**: *The norm of the Hilbert matrix operator on Bergman spaces*
- **Author(s)**: Guanlong Bao, Liu Tian, Hasi Wulan
- **Copyright**: Copyright © 2026 Guanlong Bao, Liu Tian, Hasi Wulan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13672 (`arXiv:2601.13672`, version `arXiv:2601.13672v1`); DOI: https://doi.org/10.4153/S0008439526101751; Canadian Mathematical Society (Canad. J. Math. / Canad. Math. Bull.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

* [`Papers/arxiv_2601_13672.lean`](Papers/arxiv_2601_13672/): root export module re-exporting all submodules under `namespace Papers.arxiv_2601_13672`.
* [`Curves.lean`](Papers/arxiv_2601_13672/Curves.lean): definitions and algebraic analysis of the $\alpha(p)$ and $p(\alpha)$ boundary curves (`alphaLow`, `alphaUp`, `pCurve`, `pCurveMid`, `pCurveK1Lower`, `pCurveK1Upper`, `pCurveDK`, `pCurveCritical`, `alphaCurveProp2`, `alphaCurveK1`, `alphaCurveDK`), the intersection point `(alphaIntersectE, pIntersectE)`, quadratic polynomial `kPoly` nonnegativity, curve comparisons (Remarks 3–4, Section 4), and Remark 1 counterexamples.
* [`AuxiliaryFunction.lean`](Papers/arxiv_2601_13672/AuxiliaryFunction.lean): Hilbert-kernel Beta integrability and reflection evaluation (`integrableOn_hilbertKernel`, `betaIntegral_compl_eq_pi_div_sin`), the auxiliary integral function `auxF p α r` ($F_{p,\alpha}(r)$), derivative factor `auxG p α r` ($g(r)$), endpoint limits, and nonpositivity `auxF p α r ≤ 0` on $(0, 1]$ (Lemma 2.3 and Proposition 3.1 monotonicity).
* [`NormBounds.lean`](Papers/arxiv_2601_13672/NormBounds.lean): Karapetrović lower bound (`hilbertLowerBound`), radial majorant `kernelK` and normalized norm `radialNormJ`, elementary concavity inequality (`rpow_sub_rpow_le_of_nonneg_of_pos`), Fubini upper bound (`norm_hilbertMatrixCLM_le_of_auxF_nonpos`), Proposition 2.1 (`norm_hilbertMatrixCLM_eq_of_alphaLow_le_le_alphaUp`), Proposition 3.1 (`norm_hilbertMatrixCLM_eq_of_pCurve_le`), Theorem 4.1 (`norm_hilbertMatrixCLM_eq_of_zero_le_le_alphaUp`), Remark 3 joint-satisfiability witnesses, Remark 5 coverage, and Section 4 comparison.

Reusable weighted-Bergman and Hilbert-matrix infrastructure used by this formalization lives in `PaperLib/Analysis/Complex/DiskSpace/`:

* `PaperLib/Analysis/Complex/DiskSpace/WeightedBergman.lean`: `Complex.DiskWeightedBergmanSpace p α`, radial circle-average integration, and compact point evaluation bounds.
* `PaperLib/Analysis/Complex/DiskSpace/HilbertComposition.lean`: weighted radial-dilated composition operators `hilbertWeightedCompCLM` and annulus norm bounds.
* `PaperLib/Analysis/Complex/DiskSpace/HilbertMatrix.lean`: bounded Hilbert matrix operator `hilbertMatrixCLM` on `DiskWeightedBergmanSpace p α`.
* `PaperLib/Analysis/Complex/DiskSpace/HilbertMatrixIntegral.lean`: vector-valued integral norm estimate `norm_hilbertMatrixCLM_apply_le_integral` via Minkowski's integral inequality.
* `PaperLib/Analysis/Complex/DiskSpace/HilbertLowerBound.lean`: Karapetrović's lower bound `norm_hilbertMatrixCLM_ge_pi_div_sin`.

## Scope

* **Formalization note repaired**: Remark 1, Proposition 2.1, and Theorem 4.1 in `arXiv:2601.13672v1` omit the lower bound $1/2 < p$ alongside $6p^2 - 11p + 4 \ge 0$ and $p \neq 1/3$. Both formal theorems include the sharp amended hypothesis `1 / 2 < p`, and `## Formalization Notes` documents the counterexamples verified in [`Curves.lean`](Papers/arxiv_2601_13672/Curves.lean).
