# Uniform Kreiss Boundedness Does Not Imply Strong Cesàro Boundedness (`arXiv:2609.29679`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Loris Arnold, *Uniform Kreiss boundedness does not imply strong Cesàro boundedness* (`arXiv:2609.29679`, submitted 2026-08-30).

All definitions, intermediate lemmas, and main results are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. In particular, the Montes-Rodríguez–Sánchez-Álvarez–Zemánek rotated Cesàro characterization, the Cohen–Cuny–Eisner–Lin unimodular Cesàro characterization, the Lorist–Meyries–Veraar finite-dimensional conditional Hilbert-space bases, the Riemann-integrability Lebesgue criterion on $\mathbb{T}^d$, and Weyl equidistribution on $\mathbb{T}^d$ are all proved from `Mathlib` and `TauCeti`.

## Formalization Notes

Source checked: `strong_Kreiss_does_not_imply_uniformly_Kreiss.tex` (`arXiv:2609.29679`, Loris Arnold, *Uniform Kreiss boundedness does not imply strong Cesàro boundedness*).

None.

## Source & Attribution

- **Title**: *Uniform Kreiss boundedness does not imply strong Cesàro boundedness*
- **Author(s)**: Loris Arnold
- **Copyright**: Copyright © 2026 Loris Arnold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29679v1 (`arXiv:2609.29679v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of every compiled mathematical definition, lemma, and theorem in `strong_Kreiss_does_not_imply_uniformly_Kreiss.tex` (up to `\end{document}`), including:
  - Introduction operator characterizations `eq:UKB-characterization` and `eq:SCB-characterization`, and the implication from strong Cesàro boundedness to uniform Kreiss boundedness.
  - Theorem `thm:main`: construction of a uniformly Kreiss bounded operator on a separable complex Hilbert space that is not strongly Cesàro bounded (`counterexampleOperator`, `exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded`).
  - Appendix A (`lem:lacunary-variation`, `eq:lacunary-variation`): uniform variation estimate along lacunary sequences for shifted exponential Cesàro kernels.
  - Appendix B (`lem:phase-selection`, `eq:phase-Fourier`, `eq:cd-lower`): unimodular phase selection on $\mathbb{T}^d$ with $L^1$–$L^2$–$L^4$ moment interpolation and Riemann integrability of $w \mapsto \Gamma(w) w_j$.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

All declarations live in `namespace Papers.arxiv_2609_29679` and are re-exported by `Papers/arxiv-2609.29679.lean`:

- `Papers/arxiv-2609.29679/KreissCesaroDefs.lean`: `IsUniformlyKreissBounded`, `IsStronglyCesaroBounded`, `rotatedCesaroMean`, `unimodularCesaroMean`, rotated and unimodular Cesàro characterizations (`eq:UKB-characterization`, `eq:SCB-characterization`), implication `IsStronglyCesaroBounded.isUniformlyKreissBounded`, eigenvector/intertwining formulas, and contraction/dilation benchmarks.
- `Papers/arxiv-2609.29679/LacunaryVariation.lean`: `cesaroTrigKernel`, uniform norm and periodicity properties, and `exists_lacunary_variation_bound` / `exists_lacunary_variation_bound_pointwise` (`lem:lacunary-variation`).
- `Papers/arxiv-2609.29679/ConditionalBasis.lean`: `partialSumBoundConst` ($K_\alpha = 5 / (1 - \alpha)$), `conditionalBasis`, `basisPartialSumProj`, `basisDiagMultiplier`, `basisAltMultiplier`, `basisDiagMultiplier_eq_summation_by_parts`, and the Lorist–Meyries–Veraar projection and multiplier bounds (`eq:partial-sums`–`eq:summation-by-parts`).
- `Papers/arxiv-2609.29679/DirectSumOperator.lean`: `lacunaryIndepAngles` (`eq:theta-lacunarity`, `eq:rational-independence`), `separableSpace_lp_euclideanEven`, `lpDiagCLM`, `lpSingleCLM`, and blockwise characterizations of uniform Kreiss boundedness and failure of strong Cesàro boundedness on `lp G 2`.
- `Papers/arxiv-2609.29679/PhaseSelection.lean`: `torusHaar`, `IsTorusRiemannIntegrable` via unit-box `BoxIntegral` and the Lebesgue criterion (`isTorusRiemannIntegrable_of_bounded_ae_continuous`), `phaseSelectionConstant`, `phaseSelectionMap`, and `exists_phase_selection` (`lem:phase-selection`).
- `Papers/arxiv-2609.29679/WeylEquidistribution.lean`: `kroneckerOrbit`, nonresonance under $\mathbb{Q}$-linear independence, continuous and Riemann-integrable Weyl equidistribution on $\mathbb{T}^d$, and `exists_cesaro_kroneckerOrbit_phase_approx` (`eq:sign-approximation`).
- `Papers/arxiv-2609.29679/Counterexample.lean`: `counterexampleBlock`, `CounterexampleHilbertSpace`, `counterexampleFamilyOperator`, `counterexampleOperator`, and `exists_isUniformlyKreissBounded_not_isStronglyCesaroBounded` (`thm:main`).

## Verification

Verified on the frozen repository `HEAD` using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2609_29679'`
- `lake exe axioms --module 'Papers.arxiv_2609_29679'`
