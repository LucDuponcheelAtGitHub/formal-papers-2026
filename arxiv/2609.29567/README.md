# Formalization of `arXiv:2609.29567v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manh Tuan Hoang, *"A Mathematical Study of an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard Numerical Schemes"* (`arXiv:2609.29567v1`).

## Formalization Notes

Source: Manh Tuan Hoang, *"A Mathematical Study of an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard Numerical Schemes"*, `arXiv:2609.29567v1` (`Hoang_BookChapter_August2026.tex`).

### 1. Exponential Denominator Threshold Condition (Section 3.1, Line 510)

- **Source statement**: Following Eq. (3.7) ($\phi(\Delta t) < \phi_{DC} := \min\{\phi_P, \phi_{LAS}\}$ for all $\Delta t > 0$), line 510 states:
  $$\phi(h) = \dfrac{1 - e^{-ch}}{c}, \quad c > \dfrac{1}{\phi_{DC}^{-1}}.$$
- **Mathematical issue**: Since $1 / \phi_{DC}^{-1} = \phi_{DC}$, the stated inequality $c > 1 / \phi_{DC}^{-1}$ simplifies to $c > \phi_{DC}$, which is insufficient whenever $0 < \phi_{DC} < 1$. Because $(1 - e^{-ch})/c$ strictly increases to $1/c$ as $h \to \infty$, the condition $(1 - e^{-ch})/c < \phi_{DC}$ holds for all $h > 0$ if and only if $c \ge \phi_{DC}^{-1}$ (i.e., $c \ge 1 / \phi_{DC}$), with $c > \phi_{DC}^{-1}$ being a sufficient condition matching the intended strict-inequality repair.
- **Counterexample (`Papers.arxiv_2609_29567.not_expPhi1_lt_of_gt_threshold`)**: In `Papers/arxiv_2609_29567/NSFDFirstOrder.lean`, for every $0 < \phi_{DC} < 1$, taking $c = 1 > \phi_{DC} = 1 / \phi_{DC}^{-1}$ and $h = \ln(2 / (1 - \phi_{DC})) > 0$ gives
  $$\phi(h) = 1 - \dfrac{1 - \phi_{DC}}{2} = \dfrac{1 + \phi_{DC}}{2} > \phi_{DC}.$$
- **Repair (`Papers.arxiv_2609_29567.expPhi1_lt_of_inv_lt`)**: Replacing $c > 1 / \phi_{DC}^{-1}$ with $c > \phi_{DC}^{-1}$ ensures $(1 - e^{-ch})/c < c^{-1} < \phi_{DC}$ for every $h > 0$.

### 2. Minor Typographical Slips in Section 2 (Quietly Corrected)

- **Line 231**: In the display of $F(N) = 0$ recalled from Lan et al. (2019), the recruitment parameter $\Lambda$ is printed as $A$ in $\frac{A}{\mu} - N$; the formalization (`Papers.arxiv_2609_29567.existsUnique_dee_iff` in `Papers/arxiv_2609_29567/Model.lean`) uses $\Lambda$.
- **Line 356 (Eq. (2.4))**: The final display of the Lyapunov derivative upper bound omits the positive weight $l_2$ in $-l_2\mu(N - N_0)^2$, writing $-\Lambda(N - N_0)^2 := L_1 I - \mu(N - N_0)^2$; the preceding line (line 347) and the formalization (`Papers.arxiv_2609_29567.dfeLyapunov_lieDeriv_eq` in `Papers/arxiv_2609_29567/PositivityAndDFE.lean`) retain the exact term $-l_2\mu(N - N_0)^2$.

## Source & Attribution

- **Title**: *A Mathematical Study of an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard Numerical Schemes*
- **Author(s)**: Manh Tuan Hoang
- **Copyright**: Copyright © 2026 Manh Tuan Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29567v1 (`arXiv:2609.29567v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_29567/Model.lean` | Sections 1–2 | `SISParams`, `satDenom`, `contactRate`, `satRatio`, `strictMonoOn_satRatio`, `sisField`, `sisINField`, `siToIN` conjugacy, `basicReproNumber`, `dfe`, `dee`, `existsUnique_dee_iff`, `nonnegQuadrant`, `feasibleRegion`, `isPositivelyInvariant_nonnegQuadrant`, `isPositivelyInvariant_feasibleRegion`, `totalPop_bounds` |
| `Papers/arxiv_2609_29567/PositivityAndDFE.lean` | Section 2 (Theorems 2.1, 2.3, 2.4) | `strictPos_of_isGlobalForwardODESol` (Theorem 2.1), `dfeLyapunov`, `dfeLyapunov_lieDeriv_eq`, `isGloballyAsymptoticallyStable_dfe_lyapunov` (Theorem 2.3), `castilloChavez_H1_globalStability`, `castilloChavez_H2_decomposition`, `isGloballyAsymptoticallyStable_dfe_castilloChavez` (Theorem 2.4) |
| `Papers/arxiv_2609_29567/EndemicLocalAndDulac.lean` | Section 2 (Theorem 2.2 setup) | `deeINJacobian`, `hasFDerivAt_sisINField_deeIN`, `trace_deeINJacobian_neg`, `det_deeINJacobian_pos`, `isLocallyAsymptoticallyStable_deeIN`, `isLocallyAsymptoticallyStable_dee`, `dulac_divergence_sisINField_neg`, `no_periodic_sisINField_pos` (Bendixson–Dulac exclusion) |
| `Papers/arxiv_2609_29567/EndemicStability.lean` | Section 2 (Theorem 2.2) | `exists_pos_lowerBound_I_of_one_lt_basicReproNumber` (uniform persistence), `dfeIN_notMem_omegaLimitSet_of_one_lt_basicReproNumber`, `tendsto_dee_of_one_lt_basicReproNumber`, `isGloballyAsymptoticallyStable_dee`, `isGloballyAsymptoticallyStable_nonnegQuadrant_posI_dee`, `isGloballyAsymptoticallyStableIN_dee` |
| `Papers/arxiv_2609_29567/NSFDFirstOrder.lean` | Section 3.1 (Theorem 3.1) | `IsNSFD1Step`, `nsfd1Step`, `nsfd1Iter`, `nsfd1Step_nonneg`, `nsfd1Iter_nonneg_of_lt_inv_gamma` (Theorem 3.1), `nsfd1Step_eq_self_iff_sisField_eq_zero`, `existsUnique_pos_nsfd1Step_fixedPoint_iff`, `expPhi1`, `expPhi1_lt_of_inv_lt`, `not_expPhi1_lt_of_gt_threshold`, `nsfd1_localTruncationError_isBigO` |
| `Papers/arxiv_2609_29567/NSFDSecondOrder.lean` | Sections 3.2 & 4 (Theorems 3.2–3.3, Remark 3.4) | `IsNSFD2Step`, `nsfd2Step`, `nsfd2Iter`, `nsfd2Step_nonneg`, `nsfd2Iter_nonneg` (Theorem 3.2), `nsfd2Step_eq_self_iff_sisField_eq_zero`, `nsfd2D1`, `nsfd2D2`, `nsfd2_localTruncationError_isBigO` (Theorem 3.3), `expDenom2`, `deriv_expDenom2_zero`, `deriv_deriv_expDenom2_zero` (Remark 3.4), Section 4 parameter and equilibrium witnesses |

## Formalization Scope

- All theorem statements and proofs in Sections 1–3 and all analytical parameter sets and equilibrium computations in Section 4 (Examples 4.1–4.3) of `Hoang_BookChapter_August2026.tex` (`arXiv:2609.29567v1`) are formalized inside `namespace Papers.arxiv_2609_29567`. Numerical trajectory plots in Section 4 are empirical simulations without theorem statements and are out of scope.
- All six modules (`Model`, `PositivityAndDFE`, `EndemicLocalAndDulac`, `EndemicStability`, `NSFDFirstOrder`, and `NSFDSecondOrder`) depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In addition to formalizing the paper's Dulac multiplier and Bendixson–Dulac periodic-orbit exclusion (`EndemicLocalAndDulac`), `EndemicStability` establishes global convergence to the endemic equilibrium when $\mathcal{R}_0 > 1$ (Theorem 2.2) directly under standard Lean axioms via a Volterra-type Lyapunov function $V(I, N) = \delta(I - I_* - I_*\ln(I/I_*)) + \beta\int_{N_*}^N (\psi(v) - \psi(N_*))\,dv$ (with $\psi(N) = (N - I_*)/h(N)$ strictly increasing) and Barbalat's lemma.
- See `## Formalization Notes` for details on the threshold condition typo in Section 3.1 of the source preprint.
