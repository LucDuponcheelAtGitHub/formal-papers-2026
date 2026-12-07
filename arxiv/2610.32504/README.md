# Formalization of `arXiv:2610.32504`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joint $q$-Numerical Ranges of Continuous Operator-Valued Functions** by Amin Azadi.

## Formalization Notes

The notes below record one statement adjustment and one formalization convention in our Lean 4 formalization of `q-JNR.tex` (`arXiv:2610.32504`), together with a formal Lean counterexample on the paper's carriers in `Papers/arxiv_2610_32504/Basic.lean`.

---

### 1. Nonzero Hypothesis $q \ne 0$ in Proposition 2.4(4)

- **Source location**: `q-JNR.tex:196` (`arXiv:2610.32504v1`), Section 2, Proposition 2.4(4), under the standing assumptions $|q| \le 1$ and $\dim(\mathcal{H}) \ge 2$ (`q-JNR.tex:113`, Section 1).
- **Note**: Proposition 2.4(4) states without qualification on $q \in \mathbb{C}$ ($|q| \le 1$) that
  $$
    \mathcal{W}_q(F) = \{q f\} \iff F = f I,
  $$
  where $I$ is the identity operator on $\mathcal{H}$. While the reverse implication holds for all $|q| \le 1$ (since $\dim(\mathcal{H}) \ge 2$ ensures $\mathbb{S}_q(\mathcal{H}) \ne \emptyset$), the forward implication requires $q \ne 0$: at $q = 0$, every scalar-multiple operator $F = g I$ satisfies $\langle F(s) x, y \rangle = g(s) \langle x, y \rangle = 0$ for all $(x, y) \in \mathbb{S}_0(\mathcal{H})$, so $\mathcal{W}_0(g I) = \{0\} = \{0 \cdot f\}$ for any $f \in \mathcal{C}(\Omega)$, even when $g \ne f$. In particular, $F = I$ and $f = 0$ give $\mathcal{W}_0(I) = \{0\} = \{0 \cdot f\}$ with $F \ne f I$. (Compare the single-operator characterization in Li, Mehta, and Rodman, *Linear Multilinear Algebra* **37** (1994), Theorem 3.1, which requires $q \ne 0$.)
- **Formal counterexample**:
  `Papers.arxiv_2610_32504.jointQNumericalRange_zero_singleton_ne_smul_one` (`Papers/arxiv_2610_32504/Basic.lean`), instantiated on the compact Hausdorff interval $\Omega = [0, 1]$ (`Set.Icc (0 : ℝ) 1`) and $\mathcal{H} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), verifying `(2 : Cardinal) ≤ Module.rank ℂ H`, `jointQNumericalRange F 0 = {(0 : ℂ) • f}`, and `F ≠ f • 1` for $F \equiv I$ and $f \equiv 0$.
- **Formalized statement**:
  `Papers.arxiv_2610_32504.jointQNumericalRange_eq_singleton_iff` (`Papers/arxiv_2610_32504/Basic.lean`), which adds the hypothesis `hq0 : q ≠ 0` alongside `hH : (2 : Cardinal) ≤ Module.rank ℂ H` and `hq : ‖q‖ ≤ 1`, and proves `jointQNumericalRange F q = {q • f} ↔ F = f • 1`.

### 2. Weak-Integral Characterization in Proposition 2.4(8)

- **Source location**: `q-JNR.tex:158-161` (Section 1 Notation (4), Equation (1.3)) and `q-JNR.tex:200` (`arXiv:2610.32504v1`, Section 2, Proposition 2.4(8)).
- **Note**: In Proposition 2.4(8), complex Radon measures $\mu \in \mathcal{M}(\Omega)$ on the compact Hausdorff space $\Omega$ are formalized via `TauCeti`'s canonical Borel regular complex vector-measure space `VectorMeasure.regularSubmodule Ω ℂ` (which carries `[MeasurableSpace Ω] [BorelSpace Ω]` for the Borel $\sigma$-algebra on $\Omega$). The operator $\mu F = \int_\Omega F \, d\mu \in \mathbb{B}(\mathcal{H})$ is formalized via `MeasureTheory.complexMeasureIntegral` in `PaperLib/Analysis/NormedSpace/BanachIntegral.lean`, and the intertwining identity `Papers.arxiv_2610_32504.jointQNumericalRange_complexMeasureIntegral` (`Papers/arxiv_2610_32504/Basic.lean`) is established directly from the weak-integral (Pettis) characterization of Equation (1.3), $\phi(\mu F) = \mu(\phi \circ F)$ for all $\phi \in \mathbb{B}(\mathcal{H})^*$ (`MeasureTheory.toDual_comp_eq_complexMeasureIntegral`), applied to the functionals $\phi_{x,y}(T) = \langle T x, y \rangle$. Pointwise specialization (`Papers.arxiv_2610_32504.qNumericalRange_apply_eq_image_eval`, Remark 2.5, `q-JNR.tex:215-220`) holds directly over any topological space $\Omega$ without compactness, completeness, or Borel measurability assumptions.

## Source & Attribution

- **Title**: *Joint q-Numerical Ranges of Continuous Operator-Valued Functions*
- **Author(s)**: Amin Azadi
- **Copyright**: Copyright © 2026 Amin Azadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32504 (`arXiv:2610.32504v1`); arXiv math.FA (2026) (`q-JNR.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, remarks, lemmas, propositions, theorems, and corollaries of `arXiv:2610.32504` (`q-JNR.tex`):

- **Section 1**: Background operator $q$-numerical range $W_q(T)$ and $q$-numerical radius $w_q(T)$ (including the Li–Mehta–Rodman two-sided norm bound, norm criterion, and scalar operator characterization in `PaperLib.Analysis.InnerProductSpace.QNumericalRange`), complex Radon vector-measure integration and Banach's isometric embedding into $\mathcal{C}(E_1^*)$ (`PaperLib.Analysis.NormedSpace.BanachIntegral`), and the Abtahi–Azadi realization theorem (Theorem 1.1).
- **Section 2**: Joint $q$-numerical range $\mathcal{W}_q(F)$ and joint $q$-numerical radius $\omega_q(F)$ (Definition 2.1), reduction at $q = 1$ (Remark 2.2) and operator $n$-tuple identification (Remark 2.3), algebraic, phase, adjoint, unitary, and Radon vector-measure covariance (Proposition 2.4, Remark 2.5), seminorm and norm equivalence properties (Proposition 2.6), total boundedness via Arzelà–Ascoli (Theorem 2.7), upper semicontinuity (Theorem 2.8), joint point and approximate point spectral inclusions (Definition 2.9, Theorem 2.10), finite-dimensional compactness (Lemma 2.11, Theorem 2.12, Corollary 2.13), the $\ell^2(K)$ diagonal-multiplication realization theorem (Lemma 2.14, Lemma 2.15, Theorem 2.16), and its realizations for bounded sets in $\mathbb{C}^n$ (Corollary 2.17), bounded sets in $\mathbb{C}$ (Corollary 2.18), and totally bounded sets in complex Banach spaces (Theorem 2.19, Corollary 2.20).

Every declaration in `Papers.arxiv_2610_32504` and its supporting `PaperLib` modules (`PaperLib.Analysis.InnerProductSpace.QNumericalRange` and `PaperLib.Analysis.NormedSpace.BanachIntegral`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. The added $q \ne 0$ hypothesis in Proposition 2.4(4) (with a compiling Lean counterexample) and the Equation (1.3) weak-integral characterization used in Proposition 2.4(8) are documented in `## Formalization Notes`.

## Module and Source Map

| Source section / results | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1); Li–Mehta–Rodman, Tsing, Feki et al.) | `PaperLib/Analysis/InnerProductSpace/QNumericalRange.lean` | `InnerProductSpace.qPairs`, `ContinuousLinearMap.qNumericalRange`, `ContinuousLinearMap.qNumericalRadius`, `ContinuousLinearMap.qNumericalRadiusSeminorm`, `ContinuousLinearMap.half_norm_mul_opNorm_le_qNumericalRadius`, `ContinuousLinearMap.qNumericalRadius_eq_zero_iff`, `ContinuousLinearMap.qNumericalRange_eq_singleton_iff` |
| Section 1 Notation (4) & Theorem 2.19 (Eq. (1.3)) | `PaperLib/Analysis/NormedSpace/BanachIntegral.lean` | `MeasureTheory.complexMeasureIntegral`, `MeasureTheory.continuousLinearMap_complexMeasureIntegral`, `MeasureTheory.toDual_comp_eq_complexMeasureIntegral`, `Complex.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq`, `Convex.tsum_smul_mem_closedConvexHull`, `WeakDual.dualUnitBall`, `WeakDual.evalClosedBallIsometry`, `NormedSpace.exists_linearIsometry_continuousMap`, `LinearIsometry.image_closedConvexHull_eq` |
| Section 2 (Definition 2.1, Remarks 2.2–2.3, Proposition 2.4, Remark 2.5, Proposition 2.6) | `Papers/arxiv_2610_32504/Basic.lean` | `jointQNumericalRangeFun`, `jointQNumericalRadiusFun`, `tupleQNumericalRange`, `tupleToContinuousMap`, `jointCoeff`, `jointQNumericalRange`, `jointQNumericalRadius`, `jointQNumericalRange_one`, `tupleToContinuousMap_jointQNumericalRange`, `jointQNumericalRange_exp_mul`, `jointQNumericalRange_adjoint`, `jointQNumericalRange_smul_continuousMap`, `jointQNumericalRange_eq_singleton_iff`, `jointQNumericalRange_zero_singleton_ne_smul_one`, `jointQNumericalRange_add_subset`, `jointQNumericalRange_smul_one_add`, `jointQNumericalRange_unitaryConj`, `jointQNumericalRange_complexMeasureIntegral`, `qNumericalRange_apply_eq_image_eval`, `jointQNumericalRadius_eq_iSup`, `jointQNumericalRadiusSeminorm`, `jointQNumericalRadius_eq_zero_iff_op`, `jointQNumericalRadius_eq_zero_iff`, `half_norm_mul_opNorm_le_jointQNumericalRadius`, `half_real_mul_opNorm_le_jointQNumericalRadius` |
| Section 2 (Theorems 2.7–2.8, Definition 2.9, Theorem 2.10, Lemma 2.11, Theorem 2.12, Corollary 2.13) | `Papers/arxiv_2610_32504/TopologyAndSpectrum.lean` | `totallyBounded_jointQNumericalRange`, `isCompact_closure_jointQNumericalRange`, `jointQNumericalRange_upperSemicontinuous`, `jointPointSpectrum`, `jointApproxPointSpectrum`, `mem_jointApproxPointSpectrum_iff_pointwise`, `isBounded_jointPointSpectrum`, `isBounded_jointApproxPointSpectrum`, `smul_jointPointSpectrum_subset_jointQNumericalRange`, `smul_jointApproxPointSpectrum_subset_closure_jointQNumericalRange`, `isCompact_jointQNumericalRange`, `isCompact_tupleQNumericalRange` |
| Section 1 (Theorem 1.1) & Section 2 (Lemmas 2.14–2.15, Theorem 2.16, Corollaries 2.17–2.18, Theorem 2.19, Corollary 2.20) | `Papers/arxiv_2610_32504/Realization.lean` | `exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq`, `tsum_smul_mem_closedConvexHull`, `realizationHilbertSpace`, `realizationDiracMulOp`, `realizationDiracMul`, `two_le_rank_realizationHilbertSpace`, `realizationDiracMul_jointQNumericalRange_between`, `exists_hilbertSpace_jointQNumericalRange_between`, `exists_hilbertSpace_two_le_rank_jointQNumericalRange_between`, `exists_hilbertSpace_jointNumericalRange_between`, `exists_hilbertSpace_tupleQNumericalRange_between`, `exists_hilbertSpace_qNumericalRange_between`, `exists_banach_linearIsometry_continuousMap`, `exists_hilbertSpace_banach_jointQNumericalRange_between`, `realization_unitInterval_witness`, `realization_complexDisk_witness` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.Analysis.InnerProductSpace.QNumericalRange PaperLib.Analysis.NormedSpace.BanachIntegral Papers.arxiv_2610_32504`
- Lint: `lake exe runLinter --no-build PaperLib.Analysis.InnerProductSpace.QNumericalRange PaperLib.Analysis.NormedSpace.BanachIntegral Papers.arxiv_2610_32504`
- Module system: `lake exe module-system PaperLib.Analysis.InnerProductSpace.QNumericalRange PaperLib.Analysis.NormedSpace.BanachIntegral Papers.arxiv_2610_32504`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2610_32504`
