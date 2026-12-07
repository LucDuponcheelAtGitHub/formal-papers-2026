# Formalization of `arXiv:2606.27260`: Conjecture About Arbitrary Even-Order Convexity of $w$-Optimization of the Split CIF

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Conjecture About Arbitrary Even-Order Convexity of $w$-Optimization of the Split CIF*
- **Author**: Hao Li (李颢)
- **Source**: `arXiv:2606.27260v1` (2026-06-25; formalized from the staged LaTeX source `LI_Hao_CAEOCWO.tex`, lines 1–297 up to `\end{document}`; `arxiv_metadata.json` is not present in the staged archive)
- **Umbrella Lean module**: `Papers.arxiv_2606_27260` ([`Papers/arxiv-2606.27260.lean`](Papers/arxiv_2606_27260/))
- **Axiom profile**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero `sorry`s and zero external axioms.

## Formalization Notes

Source audited: Hao Li (李颢), *Conjecture About Arbitrary Even-Order Convexity of $w$-Optimization of the Split CIF*, `arXiv:2606.27260` (2026-06-25), compiled LaTeX source `LI_Hao_CAEOCWO.tex` (lines 1–297 up to `\end{document}`; `arxiv_metadata.json` is not included in the staged archive).

### 1. Printed fourth-derivative coefficient in $\mathbf{C}_4$ (Appendix A.1, lines 230 and 234)

- **Source location**: `LI_Hao_CAEOCWO.tex`, Appendix A.1 ("Preliminary expansion"), lines 227–235, specifically lines 230 and 234.
- **Note**: In the expanded formula for $\mathbf{C}_4 \equiv \frac{d\mathbf{C}_3}{dw}$, lines 230 and 234 print
  $$+4\,\mathbf{P}_1^{-1} \frac{d^4\mathbf{P}_1}{dw^4} \mathbf{P}_1^{-1} \qquad\text{and}\qquad +4\,\mathbf{P}_2^{-1} \frac{d^4\mathbf{P}_2}{dw^4} \mathbf{P}_2^{-1},$$
  whereas differentiating $\mathbf{C}_3$ (`lines 223–226`, where $\mathbf{P}_i^{-1} \frac{d^3\mathbf{P}_i}{dw^3} \mathbf{P}_i^{-1}$ carries coefficient $+1$) gives coefficient **$+1$** on both terms:
  $$+\mathbf{P}_1^{-1} \frac{d^4\mathbf{P}_1}{dw^4} \mathbf{P}_1^{-1} \qquad\text{and}\qquad +\mathbf{P}_2^{-1} \frac{d^4\mathbf{P}_2}{dw^4} \mathbf{P}_2^{-1}.$$
  Only with coefficient $+1$ does $\mathbf{C}_4$ match $\frac{d\mathbf{C}_3}{dw}$, satisfy Eq. (15d) (line 215) for $\frac{d^4}{dw^4}\mathrm{tr}\{\mathbf{P}(w)\}$, and agree with the variable-transformed formula Eq. (18d) (line 258):
  $$\mathbf{C}_4 = \frac{24}{w_1^4}(\mathbf{I} - \mathbf{P}_1^{-1}\mathbf{D}_1)^3 \mathbf{P}_1^{-1}\mathbf{D}_1\mathbf{P}_1^{-1} + \frac{24}{w_2^4}(\mathbf{I} - \mathbf{P}_2^{-1}\mathbf{D}_2)^3 \mathbf{P}_2^{-1}\mathbf{D}_2\mathbf{P}_2^{-1}.$$
- **Counterexample (`Papers.arxiv_2606_27260.SplitCif.erratum_C4_finTwo_witness` in [`AppendixDerivatives.lean`](Papers/arxiv_2606_27260/AppendixDerivatives.lean))**: Taking $n = 2$ and $\mathbf{P}_{1d} = \mathbf{P}_{1i} = \mathbf{P}_{2d} = \mathbf{P}_{2i} = I_2$ (all symmetric positive definite, satisfying every standing assumption of Section 2.1) at $w = \frac{1}{2} \in (0, 1)$:
  - the true matrix derivative (`Papers.arxiv_2606_27260.SplitCif.splitCifC4`) is $\frac{512}{81} I_2$, matching both $\frac{d\mathbf{C}_3}{dw}(\frac{1}{2})$ and Eq. (18d);
  - the printed $+4$ expression (`Papers.arxiv_2606_27260.SplitCif.splitCifC4Printed`) evaluates to $\frac{41984}{81} I_2 = \left(\frac{512}{81} + 512\right) I_2$, disagreeing with $\frac{d\mathbf{C}_3}{dw}(\frac{1}{2})$ and Eq. (18d), and shifting the right-hand side of Eq. (15d) at $w = \frac{1}{2}$ away from $\frac{d^4}{dw^4}\mathrm{tr}\{\mathbf{P}(w)\}$ by $2304$.
- **Formalization repair**: [`AppendixDerivatives.lean`](Papers/arxiv_2606_27260/AppendixDerivatives.lean) defines `Papers.arxiv_2606_27260.SplitCif.splitCifC4` using the corrected coefficient $+1$ (alongside `Papers.arxiv_2606_27260.SplitCif.splitCifC4Printed` for the counterexample) and proves `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifC3`, `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov_eq`, `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq`, `Papers.arxiv_2606_27260.SplitCif.splitCifC4_eq_varSimple`, and `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq_varSimple`.

## Source & Attribution

- **Title**: *Conjecture About Arbitrary Even-Order Convexity of $w$-Optimization of the Split CIF*
- **Author(s)**: Hao Li
- **Copyright**: Copyright © 2026 Hao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27260 (`arXiv:2606.27260`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, optimization equivalence, special-case proof, and Appendix A derivative expansion in the compiled LaTeX source is formalized faithfully in Lean 4 on canonical `Matrix`, `PosSemidef`, `PosDef`, Loewner-order, `ContDiffOn`, and `iteratedDeriv` types:

- **Open conjecture status**: The general arbitrary even-order convexity conjecture for the Split CIF log-determinant and trace $w$-optimization objectives (Section 2.2, Eq. (7)) is an open mathematical problem and is formalized as a `Prop` predicate (`Papers.arxiv_2606_27260.SplitCif.SplitCifArbitraryEvenOrderConvexity`). Conditional conventional-convexity corollaries take this predicate as an explicit hypothesis.
- **Unconditionally proved special cases**: Both special cases of Section 3.1—the Kalman filter reduction ($\mathbf{P}_{1d} = \mathbf{P}_{2d} = 0$) and the covariance intersection reduction ($\mathbf{P}_{1i} = \mathbf{P}_{2i} = 0$)—are proved unconditionally with standard axioms, including all inductive derivative formulas and even-order Loewner matrix convexity in the covariance intersection case.
- **Appendix A formalization note**: A single printed coefficient discrepancy in the expansion of $\mathbf{C}_4$ (`LI_Hao_CAEOCWO.tex`, lines 230 and 234) is repaired and accompanied by a positive-definite $2 \times 2$ counterexample in `## Formalization Notes`.

## Module Overview

| Section / Topic | Source References | Lean Module |
|:--- |:--- |:--- |
| Matrix curve calculus, cyclic trace, sandwich positivity & $t = 0$ rational extension | Eq. (11), Eq. (1), Eq. (13) | [`MatrixCalculus.lean`](Papers/arxiv_2606_27260/MatrixCalculus.lean) |
| Split CIF covariance formulation, boundary limits, Loewner positivity, smoothness & optimization | Section 2.1, Eq. (1), Eq. (2), Eq. (3), Eq. (4), Eq. (5) | [`SplitCifModel.lean`](Papers/arxiv_2606_27260/SplitCifModel.lean) |
| $m$-th-order convexity, even-order conjecture, `[0, 1]` extension, reindexing & `Fin 2` witnesses | Section 2.2, Eq. (6), Eq. (7) | [`ConvexityConjecture.lean`](Papers/arxiv_2606_27260/ConvexityConjecture.lean) |
| Unconditional proofs of both special cases (Kalman filter & Covariance Intersection) | Section 3.1, Eq. (8), Eq. (9), Eq. (10), Eq. (12), Eq. (13), Eq. (14) | [`SpecialCases.lean`](Papers/arxiv_2606_27260/SpecialCases.lean) |
| Appendix A trace derivatives up to order 4, $\mathbf{C}_1$–$\mathbf{C}_4$, variable transformations & $\mathbf{C}_4$ witness | Appendix A, Eq. (15), Eq. (16), Eq. (17), Eq. (18), Eq. (19) | [`AppendixDerivatives.lean`](Papers/arxiv_2606_27260/AppendixDerivatives.lean) |
| Umbrella export & documentation | — | [`arxiv-2606.27260.lean`](Papers/arxiv_2606_27260/) |

## Mathematical Highlights

1. **Boundary limits and real-analytic extension across $[0, 1]$ (`SplitCifModel.lean`, `MatrixCalculus.lean`)**:
   When $\mathbf{P}_{1d}$ or $\mathbf{P}_{2d}$ is singular positive semidefinite (with $\mathbf{P}_{1d} + \mathbf{P}_{1i} > 0$ and $\mathbf{P}_{2d} + \mathbf{P}_{2i} > 0$), $(w^{-1}\mathbf{P}_{1d} + \mathbf{P}_{1i})^{-1}$ does not coincide at $w = 0$ with naive zero-totalization $\mathbf{P}_{1i}^{-1}$. By spectral orthogonal block splitting on $\ker(\mathbf{P}_{1d}) \oplus \mathrm{im}(\mathbf{P}_{1d})$, `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_inv_smul_add` constructs a real-analytic (`ContDiffOn ℝ ω`) rational extension across $t = 0$, proving existence of the one-sided boundary limits at $w = 0^+$ and $w = 1^-$, positive definiteness of $\mathbf{P}(w)$ throughout $[0, 1]$ (`Papers.arxiv_2606_27260.SplitCif.splitCifCov_posDef`), real-analyticity of all objectives on an open neighborhood of $[0, 1]$, existence of minimizers on $[0, 1]$, and exact equivalence between $\det(\mathbf{P}(w))$ and $\ln\det(\mathbf{P}(w))$ minimization (`Papers.arxiv_2606_27260.SplitCif.isMinOn_splitCifDetObj_iff_logDetObj`).
2. **Conjecture formulation, boundary equivalence, and index-type invariance (`ConvexityConjecture.lean`)**:
   `Papers.arxiv_2606_27260.SplitCif.SplitCifArbitraryEvenOrderConvexity` is stated over `Fin d` and lifted to arbitrary finite index types `[Fintype ι] [DecidableEq ι]` via `Papers.arxiv_2606_27260.SplitCif.splitCifEvenConvexity_of_arbitraryEvenOrderConvexity`. Equivalence between `(0, 1)` iterated derivatives and `[0, 1]` restricted derivatives is established in `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetEvenConvexity_iff_Icc` and `Papers.arxiv_2606_27260.SplitCif.splitCifTraceEvenConvexity_iff_Icc`, alongside concrete `Fin 2` non-vacuity (`Papers.arxiv_2606_27260.SplitCif.splitCif_standing_witness_finTwo`) and $k = 0$ sharpness (`Papers.arxiv_2606_27260.SplitCif.not_logDet_zeroOrder_convexity_finTwo`) witnesses.
3. **Complete proofs for the Kalman filter and covariance intersection special cases (`SpecialCases.lean`)**:
   For $\mathbf{P}_{1d} = \mathbf{P}_{2d} = 0$, $\mathbf{P}(w)$ is constant so all positive-order derivatives vanish (`Papers.arxiv_2606_27260.SplitCif.splitCif_first_special_case`). For $\mathbf{P}_{1i} = \mathbf{P}_{2i} = 0$, $\mathbf{P}(w) = (w\mathbf{A} + \mathbf{B})^{-1}$ across all $w \in [0, 1]$, yielding exact factorial-power derivative formulas of arbitrary order, square-root sandwich positive semidefiniteness for even orders $2k$, and non-commuting $2 \times 2$ instantiations (`Papers.arxiv_2606_27260.SplitCif.splitCif_second_special_case`, `Papers.arxiv_2606_27260.SplitCif.splitCif_special_cases_witness_finTwo`).
4. **Appendix A expansions (`AppendixDerivatives.lean`)**:
   Formalizes the exact derivative chain $\mathbf{C}_{j+1} = d\mathbf{C}_j/dw$, preliminary expansions of $d^m \mathbf{P}/dw^m$ and $d^m \mathrm{tr}\{\mathbf{P}\}/dw^m$ for $m = 1, 2, 3, 4$, the transformed variables $\mathbf{D}_1, \mathbf{D}_2, w_1, w_2$, and all closed-form identities in Eq. (18) and Eq. (19).
