# A note on absolutely minimal extensions in finite metric spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Domínguez Corella and Trí Minh Lê, *"A note on absolutely minimal extensions in finite metric spaces"* (`arXiv:2601.09840v1`).

## Formalization Notes

Formalization notes for Alberto Domínguez Corella and Trí Minh Lê, *"A note on absolutely minimal extensions in finite metric spaces"* (`CL_2026_Discrete_AMLE.tex`, `arXiv:2601.09840v1`).

None.

## Source & Attribution

- **Title**: *A note on absolutely minimal extensions in finite metric spaces*
- **Author(s)**: Alberto Domínguez Corella, Trí Minh Lê
- **Copyright**: Copyright © 2026 Alberto Domínguez Corella, Trí Minh Lê (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09840 (`arXiv:2601.09840v1`, submitted 2026-01-14); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2601_09840.lean`](Papers/arxiv_2601_09840/): Top-level export module importing all components below.
- [`Papers/arxiv_2601_09840/Basic.lean`](Papers/arxiv_2601_09840/Basic.lean): Difference-quotient representation of `Metric.lipschitzSeminorm`, minimal Lipschitz extensions (`IsMinimalLipschitzExt`), McShane and Whitney extremal extensions (`mcShaneExt`, `whitneyExt`), convex combinations (`mcShaneWhitneyConvexComb`), Juutinen's set-family-relative AMLE (`IsRelativeAMLE`, Definition 1.1), monotonicity in the test family (`Set.univ` vs `𝒫 Aᶜ`), and the equivalence with open-set frontier AMLEs (`Metric.IsAMLEOn`) in real Hilbert spaces.
- [`Papers/arxiv_2601_09840/FiniteExistence.lean`](Papers/arxiv_2601_09840/FiniteExistence.lean): Compactness of the set of minimal Lipschitz extensions on finite metric spaces, existence of AMLEs relative to `𝒫 Aᶜ` on four-point metric spaces (`exists_isRelativeAMLE_four_point`, Proposition 1.2), and existence on `n`-point metric spaces when `|X \ A| ≤ 2` (`exists_isRelativeAMLE_of_encard_compl_le_two`, `exists_isRelativeAMLE_of_card_sub_two`, Remark 2.1).
- [`Papers/arxiv_2601_09840/CounterexampleFive.lean`](Papers/arxiv_2601_09840/CounterexampleFive.lean): Explicit five-point metric space `FivePointSpace` and two-point domain `fivePointDomain` admitting no AMLE relative to `𝒫 Aᶜ` (`not_exists_isRelativeAMLE_fivePoint`, `exists_five_point_no_relative_amle`, Theorem 1.3), isometric embedding into `EuclideanSpace ℝ (Fin d)` for every `d ≥ 1` (`exists_isometry_fivePointSpace_euclideanSpace`, Remark 1.4(i)), generalization to `n`-point metric spaces for every `n ≥ 5` (`exists_n_point_no_relative_amle`, Remark 1.4(ii)), and failure of AMLEs relative to `2^X` (`not_exists_isRelativeAMLE_univ_fivePoint`, Remark 1.4(iii)).
- [`Papers/arxiv_2601_09840/RemarksAndExamples.lean`](Papers/arxiv_2601_09840/RemarksAndExamples.lean):
  - Four-point example between `mcShaneExt` and `whitneyExt` failing to be a minimal Lipschitz extension (`not_isMinimalLipschitzExt_fourNodeBadBetween`, Remark 2.2).
  - Continuum of distinct relative AMLEs `nonUniqueAMLEFamily t` (`t ∈ [-1, 3]`) on a four-vertex weighted graph (`isRelativeAMLE_nonUniqueAMLEFamily`, `nonUniqueAMLEFamily_ne`, Remark 2.3).
  - Discrete infinity Laplace equation (`IsDiscreteInfHarmonic`, `IsCompleteGraphInfHarmonic`), explicit midrange solution on complete graphs (`completeGraphInfHarmonicExt`), and four-point counterexample showing discrete infinity-harmonic extensions need not be minimal Lipschitz extensions (`not_isMinimalLipschitzExt_fourNodeInfHarmonic`, Remark 2.4).
  - Non-Euclidean five-point metric space `NonEuclideanFivePointSpace` not isometrically embeddable into any real inner product space (`not_exists_isometry_nonEuclideanFivePoint`) and admitting no AMLE relative to `𝒫 Aᶜ` (`not_exists_isRelativeAMLE_nonEuclideanFivePoint`, Remark 2.5).
