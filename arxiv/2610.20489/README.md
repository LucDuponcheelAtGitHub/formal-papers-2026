# Uniform $L^2$-Bounds for the $n$-th Calderón Commutator on Lipschitz Graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors:** Joan Hernández, Joan Mateu, Laura Prat
* **Paper:** *Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs*
* **arXiv:** [`arXiv:2610.20489v3`](https://arxiv.org/abs/2610.20489) (2026)

## Overview & Scope

This repository provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2610.20489v3`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The main result establishes that for every real Lipschitz function $A : \mathbb{R} \to \mathbb{R}$
and every integer $n \ge 1$, the $n$-th Calderón commutator operator $T_{A, n}$ is bounded on
$L^2(\mathbb{R})$ with operator norm controlled independently of $n$:
$$
\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C \, \|A'\|_\infty^n,
$$
where $C > 0$ is an absolute constant independent of $A$ and $n$.

## Paper-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Main Theorem 1 (`thm:main`) | `Papers.arxiv_2610_20489.MainTheorem` | `uniform_calderon_commutator_bound`, `uniform_calderon_commutator_bound_of_lipschitzWith` |
| Section 2.1–2.2, Eq. (2.1), Lemma 2 (`lem:weak`), Eq. (2.2) | `Papers.arxiv_2610_20489.Basic` | `IsTestFunction`, `pairingLp`, `opNorm_le_of_pairingLp_bound`, `exists_antisymm_diff_bound`, `WeakKernelData.tendsto_truncated_bilinear`, `calderonBilinearForm` |
| Section 2.2, Weak-$L^2$ operator $T_{A, n}$ | `Papers.arxiv_2610_20489.CalderonOperator` | `exists_isTestFunction_approx_L2`, `exists_unique_op_of_testBilinear`, `minLipConst`, `calderonOp`, `calderonOp_of_lipschitzZero`, `calderonOp_const_mul` |
| Section 2.3, Definition 3 (`def:CM`), Theorem 4 (`thm:CMM`) | `Papers.arxiv_2610_20489.CauchyGraph` | `IsRotatedLipschitzGraph`, `cmmConstant`, `cmmConstant_spec`, `cmmConstant_mono` |
| Section 3, Lemma 5 (`lem:cone`), Lemma 6 (`lem:angle`) | `Papers.arxiv_2610_20489.ConeGeometry` | `closedSector`, `mem_closedSector_iff`, `ConeCurveData.bilipschitz`, `ConeCurveData.isRotatedLipschitzGraph`, `ConeCurveData.integral_arcLength`, `visualAngle`, `exists_bisector_segment_subset_closedSector`, `cos_visualAngle`, `visualAngle_eq_arg_sub_arg` |
| Section 4, Eq. (4.1) (`eq:boundK`), Proposition 7 (`prop:rlambda`) | `Papers.arxiv_2610_20489.ComplexFamily` | `deformedCurve`, `deformedCauchyKernel`, `deformedBilinearForm`, `norm_deformedCauchyKernel_le`, `norm_deformedBilinearForm_le` |
| Section 5, Lemma 8 (`lem:coef`), Corollary 9 (`cor:principle`) | `Papers.arxiv_2610_20489.ContourExtraction`, `Papers.arxiv_2610_20489.CalderonOperator` | `PiecewiseC1Contour`, `cauchy_monomial_div_sub`, `calderonBilinearForm_eq_contourIntegral`, `opNorm_calderonOp_le_contourIntegral` |
| Section 6, Circular $O(\log n)$ bound | `Papers.arxiv_2610_20489.CircularBound` | `circleContour_one_add_inv_lipBound`, `circleContour_one_add_inv_arcIntegral_le`, `opNorm_calderonOp_le_log_bound` |
| Section 6, Definition 10 (`def:contour`), Lemmas 11–12 (`lem:jordan`, `lem:angular`) | `Papers.arxiv_2610_20489.SpecialContour` | `specialContour`, `specialContour_isPositivelyOrientedJordanEnclosingUnitSegment`, `visualAngle_le_of_mem_specialContour`, `graphLipBound_le_M0_of_mem_specialContour` |
| Section 6, Lemma 13 (`lem:integral`) | `Papers.arxiv_2610_20489.MainTheorem` | `exists_uniform_specialContour_integral_bound` |
| Section 7, Remarks (`sec:remarks`) | `Papers.arxiv_2610_20489.MainTheorem` | `calderonOp_affine` |

## Formalization Notes

- **Manuscript revision (`arXiv:2610.20489v3`):** This package is formalized 1:1 against the `arXiv:2610.20489v3` manuscript (`calderon_commutators_uniform_def.tex`), including the six-piece keyhole-lens contour $\Gamma_\delta$ (`specialContour` in `SpecialContour.lean`, Definition 10, Lemmas 11–12) and uniform integral bound (`exists_uniform_specialContour_integral_bound` in `MainTheorem.lean`, Lemma 13) of Section 6.
- **Operator & Lipschitz constant conventions:** $\|A'\|_\infty$ is formalized as `minLipConst A` (the infimal Lipschitz constant of $A : \mathbb{R} \to \mathbb{R}$), and $T_{A, n}$ (`calderonOp A n`) is constructed via its weak-$L^2$ bilinear representation `calderonBilinearForm` on $C_c^\infty(\mathbb{R})$ (`pairingLp_calderonOp_toLp`), together with the $\varepsilon \to 0^+$ limit of truncated commutators (`tendsto_pairing_truncatedCalderonOp_calderonOp`).
- **Totalizations:** `secantSlope`, `calderonKernel`, and `deformedCauchyKernel` are totalized to $0$ on the diagonal $x = y$, and `calderonOp` is totalized to $0$ outside the Lipschitz / $n \ge 1$ domain.

## Source & Attribution

* **Title:** Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs
* **Authors / Creators:** Joan Hernández, Joan Mateu, Laura Prat
* **Copyright:** Copyright © 2026 Joan Hernández, Joan Mateu, Laura Prat (retained under the license below)
* **Source:** [`arXiv:2610.20489v3`](https://arxiv.org/abs/2610.20489) (`math.AP`, 2026-10-29)
* **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
* **Adaptation Notice:** The Lean 4 formalization files in `Papers/arxiv_2610_20489/` together with `README.md` are an AI-generated formalization adapted from the source preprint.
* **Non-Endorsement:** No endorsement of this formalization by the original authors or by Creative Commons is implied.
