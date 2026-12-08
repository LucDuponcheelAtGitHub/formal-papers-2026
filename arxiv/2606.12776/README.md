# 18-Variable Diophantine Undecidability over $\mathbb{Z}[i]$ (`arXiv:2606.12776v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An AI Proof of 18-Variable Undecidability for Diophantine Equations over $\mathbb Z[i]$* by Yuchen Ding and Junfeng Li.

## Source & Attribution

- **Title**: *An AI Proof of 18-Variable Undecidability for Diophantine Equations over $\mathbb Z[i]$*
- **Author(s)**: Yuchen Ding and Junfeng Li
- **Source**: [https://arxiv.org/abs/2606.12776v1](https://arxiv.org/abs/2606.12776v1) (`arXiv:2606.12776v1`, submitted 2026-06-11)
- **Copyright**: Copyright © 2026 Yuchen Ding and Junfeng Li (retained under the license).
- **Source Paper License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legalcode at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the licensed material is offered as-is and as-available, without representations or warranties of any kind.
- **Modifications & Non-Endorsement**: The Lean 4 modules (`Papers/arxiv_2606_12776/*.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint (`zi18.tex`); no endorsement by the original authors or licensors is implied.

## Scope

- **Matiyasevič–Sun reductions over `GaussianInt` ($\mathbb{Z}[i]$)**: Conjunction encoding ($X^2 + 2 Y^2 = 0$), the relation-combining polynomial `GaussianInt.combineSquaresDvdPoly`, the Pell-3 integer test (`GaussianInt.intTestEq`, `GaussianInt.intTestSq`), the rationality criterion over $\mathbb{Q}(i)$ (`GaussianInt.msDenom`, `GaussianInt.msRatioSum`), and the one-variable nonzero-divisibility gadget $Q(R) = (2 R + 1)(3 R + 1)$ (`GaussianInt.nonzeroDivGadget`, `Int.exists_dvd_nonzeroDivGadget`).
- **Explicit $18$-variable reduction and undecidability**: `Papers.arxiv_2606_12776.combinedPolyFor` (`exists_aeval_combinedPolyFor_iff`, `computable_combinedPolyFor`) encodes any $10$-unknown nonzero system over $\mathbb{Z}$ as a single integer polynomial in $18$ Gaussian-integer unknowns — avoiding both the clearing-denominator variable (via $\mathcal{Y}^{10} \in \mathbb{Z}$ and $\mathcal{Y}^{11} + \sum_{k=1}^{10} Z_k \mathcal{Y}^{10 - k} \in \mathbb{Z}$) and the extra nonzero variable (via $Q(R)$ inside $f(9 B_0, B_1, Z_{10} V_0 V_1, Q(R), M) = 0$) — yielding `gaussianInt_eighteen_var_undecidable` and `gaussianInt_eighteen_var_coeff_undecidable` from Sun's $10$-unknown Diophantine representation theorem over $\mathbb{Z}$ (`Papers.arxiv_2606_12776.Prerequisites.NumberTheory.Diophantine.FixedUnknowns`).

## Axioms

All declarations in this formalization depend solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Sun's $10$-unknown fixed-variable theorem over $\mathbb{Z}$ is proved unconditionally in `Papers.arxiv_2606_12776.Prerequisites.NumberTheory.Diophantine.FixedUnknowns`.

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1 | [`MainTheorem.lean`](Papers/arxiv_2606_12776/MainTheorem.lean) | `Papers.arxiv_2606_12776.gaussianInt_eighteen_var_undecidable`, `gaussianInt_eighteen_var_coeff_undecidable` |
| Section 2, Lemma 1 | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `conjunction_eq_zero_iff`, `combineEqListGaussianInt`, `exists_combineEq_gaussianInt_system`, `aeval_combineEqList_int_system_iff` |
| Section 2, Lemma 2 | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `combining_squares_dvd_iff` |
| Section 2, Lemma 3 & Eqs. (1)–(2) | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `integer_test_iff`, `exists_int_witness_of_isInt` |
| Section 2, Lemma 4 | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `rationality_criterion` |
| Section 2, Eq. (3) | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `sun_fixed_variable_input` |
| Section 2, Lemma 5 | [`AuxiliaryFacts.lean`](Papers/arxiv_2606_12776/AuxiliaryFacts.lean) | `nonzeroDivGadget_ne_zero`, `exists_dvd_nonzeroDivGadget_int_and_gaussianInt` |
| Section 3, Eqs. (4)–(15) | [`MainTheorem.lean`](Papers/arxiv_2606_12776/MainTheorem.lean) | `polyCalY`, `polyT`, `polyW`, `polyU`, `polyE`, `polyB`, `polyC0`, `polyC1`, `polyN`, `polyQ`, `polyFCombine`, `combinedPolyFor`, `aeval_polyW_div_polyCalY_pow_ten`, `aeval_polyC0_ne_polyC1`, `isSquare_aeval_polyC0_iff`, `aeval_polyFCombine_eq_zero_imp_ne_zero`, `exists_aeval_combinedPolyFor_iff`, `computable_combinedPolyFor` |
