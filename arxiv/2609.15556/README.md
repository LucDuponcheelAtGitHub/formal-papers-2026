# Formalization of `arXiv:2609.15556`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *A sharp bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling*
**Authors:** Sebastian Neumayer, Tino Ullrich
**Source:** `arXiv:2609.15556` (dated 2026-09-14; compiled text of `main.tex`)

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *A sharp bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling*
- **Author(s)**: Sebastian Neumayer, Tino Ullrich
- **Copyright**: Copyright © 2026 Sebastian Neumayer, Tino Ullrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15556 (`arXiv:2609.15556v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, theorems, propositions, and corollaries in the compiled paper in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. All results are stated on canonical Hilbert space, continuous linear operator, $\ell_\infty(D, \mathbb{K})$ (`lp ∞`), and reproducing kernel Hilbert space (`RKHS`) types, with no unproved hypothesis callbacks or conditional assumptions.

* **Upper bound (Theorem 1.1, Part 1):** `KernelDesign.linearSamplingWidth_rkhs_le_gelfandWidth` establishes
  $$g_m^{\mathrm{lin}}(B_{\mathcal{H}_K})_\infty \le \frac{m+1}{m-n+1}\, c_n(B_{\mathcal{H}_K})_\infty$$
  for all $1 \le n \le m$ and every scalar RKHS $\mathcal{H}_K$ over real or complex scalars with bounded kernel (including empty domains $D$ as a degenerate case where both widths vanish).
* **Sharpness (Theorem 1.1, Part 2):** `KernelDesign.exists_rkhs_strictlyPosDef_linearSamplingWidth_gt` constructs, for each $1 \le n \le m$ and $C < (m+1)/(m-n+1)$, a nonempty domain $D = \mathrm{Fin}\,(m+1)$ and a complex RKHS `KernelDesign.sharpDesignRKHS` with strictly positive definite bounded kernel (with diagonal bounded by $1$) such that $g_m^{\mathrm{lin}} > C\, c_n$.
* **Section 1 Oversampling Corollaries:** Same-index recovery $m = n$ (Eq. (1.6)), double oversampling $m = 2n$ (`\eqref{f21}`), and constant oversampling $m = \lceil bn \rceil$ ($b > 1$, `\eqref{eq:b}`).
* **Infinite-Dimensional Witness:** `KernelDesign.NatGeomDiagSpace` realizes the diagonal strictly positive definite bounded kernel $K(i, j) = \delta_{ij} 2^{-i}$ on $\mathbb{N}$ as a genuinely infinite-dimensional bounded RKHS with strictly positive Gelfand widths, verifying joint satisfiability of all main-theorem hypotheses in the intended infinite-dimensional domain.

## Module Structure

### Reusable Approximation Modules

* `PaperLib/Analysis/Approximation/SubsetWidth.lean` — `Metric.subsetWidth` ($\tau_m(S)$), its calculus and isometric invariance, Gram-determinant span-drop and Schur complement determinant splitting, adjugate inverse-Gram trace inequalities, Eckart–Young–Mirsky tail eigenvalue projection bounds, and a strict $d_1 < \tau_1$ separation witness in $\mathbb{R}^2$.
* `PaperLib/Analysis/Approximation/SamplingWidth.lean` — `Metric.linearSamplingWidth` ($g_m^{\mathrm{lin}}$), `Metric.gelfandWidth` ($c_n$), `Metric.approxWidth` ($a_n$), the Hilbert-domain identity $c_n = a_n$ (`Metric.gelfandWidth_eq_approxWidth`), the bounded scalar RKHS embedding `RKHS.toLpInftyCLM`, kernel translate dictionary `RKHS.kernelTranslateSet`, nodal span `RKHS.nodalSpan`, power function `RKHS.powerFun`, and general RKHS width transference identities.

### Paper Modules (`Papers/arxiv_2609_15556/`)

| Paper Section / Label | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2: `\label{thm:hilbert}`, `\label{cor:rb}` | [`HilbertSelection.lean`](Papers/arxiv_2609_15556/HilbertSelection.lean) | `KernelDesign.subsetWidth_le_kolmogorovWidth`, `KernelDesign.div_add_one_le_div_sub_one_of_ceil_le`, `KernelDesign.subsetWidth_ceil_le`, `KernelDesign.subsetWidth_two_mul_le` |
| Section 3: `\label{prop:sharp-index}`, `\eqref{eq:constant-diagonal}`, `\eqref{eq:lifted-vectors}` | [`SharpnessDesign.lean`](Papers/arxiv_2609_15556/SharpnessDesign.lean) | `KernelDesign.dftOrthonormalBasis`, `KernelDesign.dftLowSubspace`, `KernelDesign.sharpLiftOp`, `KernelDesign.sharpDesignVec`, `KernelDesign.kolmogorovWidth_sharpDesignSet`, `KernelDesign.subsetWidth_sharpDesignSet`, `KernelDesign.ratio_sharpDesignSet`, `KernelDesign.tendsto_ratio_sharpDesignSet`, `KernelDesign.exists_sharpDesignSet_ratio_gt`, `KernelDesign.sharpDesign_proposition` |
| Section 4: `\label{prop:sampling-dict}`, `\label{prop:gelfand-dict}` | [`KernelDictionary.lean`](Papers/arxiv_2609_15556/KernelDictionary.lean) | `KernelDesign.linearSamplingWidth_rkhs_eq_subsetWidth`, `KernelDesign.gelfandWidth_rkhs_eq_approxWidth`, `KernelDesign.approxWidth_rkhs_eq_kolmogorovWidth`, `KernelDesign.gelfandWidth_rkhs_eq_kolmogorovWidth`, `KernelDesign.gelfand_dict_eq`, `KernelDesign.kolmogorovSpaceOfFrame` |
| Section 1 & Section 4 proof: `\label{thm:main}`, Eq. (1.6), `\eqref{f21}`, `\eqref{eq:b}` | [`MainTheorem.lean`](Papers/arxiv_2609_15556/MainTheorem.lean) | `KernelDesign.linearSamplingWidth_rkhs_le_gelfandWidth`, `KernelDesign.linearSamplingWidth_rkhs_self_le`, `KernelDesign.linearSamplingWidth_rkhs_ceil_le`, `KernelDesign.linearSamplingWidth_rkhs_two_mul_le_ratio`, `KernelDesign.linearSamplingWidth_rkhs_two_mul_le`, `KernelDesign.sharpDesignRKHS`, `KernelDesign.exists_rkhs_strictlyPosDef_linearSamplingWidth_gt`, `KernelDesign.NatGeomDiagSpace` |
| Umbrella export | [`../arxiv-2609.15556.lean`](Papers/arxiv_2609_15556/) | Re-exports all four paper modules |
