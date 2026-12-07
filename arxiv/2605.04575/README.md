# Multiplicative Spectral Functions on Some Banach Function Algebras (`arXiv:2605.04575`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nahid Bayati and Fereshteh Sady, *Multiplicative spectral functions on some Banach function algebras* (`arXiv:2605.04575`), establishing rigidity, linearity, and character criteria for multiplicative spectral functionals $\varphi \colon A \to \mathbb{C}$ ($\varphi(ab) = \varphi(a)\varphi(b)$ and $\varphi(a) \in \sigma(a)$ for all $a, b \in A$) on natural Banach function algebras $A$ on a compact Hausdorff space $X$.

## Formalization Notes

None. Every mathematical definition, lemma, proposition, theorem, remark, and corollary in Nahid Bayati and Fereshteh Sady, *Multiplicative spectral functions on some Banach function algebras* (`arXiv:2605.04575`), holds verbatim and is formalized without modification.

### Minor Typographical Notes

- **Introduction and Section 2 phrasing**: In the preprint text, `$1 \notin \ker(\varphi)$` appears once in place of `$1 \notin \mathrm{span}(\ker(\varphi))$` (which is the intended condition throughout the abstract, Proposition 3.1(ii), Lemma 3.6, Theorem 3.7, Corollary 3.8, Theorem 3.10, and Corollary 3.11), and `$x_0 \in A$` appears once in place of `$x_0 \in X$` when introducing $P_{x_0}(A)$.
- **Remark 3.4 (second assertion)**: The second assertion of Remark 3.4—that $\varphi(h) \in \{0, 1\}$ whenever $A$ is a natural uniform algebra on $X$, $h \in P_{x_0}(A)$, and $1$ is not a limit point of $h(X)$—does not require the standing hypothesis $\mathrm{ch}(A) = X$ of Proposition 3.1, and is formalized without that hypothesis in `IsUniformAlgebra.peaking_apply_eq_zero_or_one_of_not_accPt_one`.

## Source & Attribution

- **Title**: *Multiplicative spectral functions on some Banach function algebras*
- **Author(s)**: Nahid Bayati, Fereshteh Sady
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.04575 (`arXiv:2605.04575v1`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Formalization (`Papers.arxiv_2605_04575`)

- [`Papers/arxiv_2605_04575.lean`](Papers/arxiv_2605_04575/): root export module re-exporting all six formalization modules.
- [`Papers/arxiv_2605_04575/SpectrumAndPeaking.lean`](Papers/arxiv_2605_04575/SpectrumAndPeaking.lean): nonnegative cone `nonnegCone` ($A_+$), spectrum identification `spectrum_eq_range` ($\sigma(f) = f(X)$), unique associated point `associatedPoint` ($x_0 \in X$), strong boundary peaking approximation `exists_peakingFunction_lt_of_mem_strongBoundary`, infimum characterization `norm_eval_eq_sInf_norm_mul_peaking_exp` (Lemma 2.1), Bishop property `HasBishopProperty` (Definition 3.5), and Proposition 3.1 (`norm_apply_le_eval_associatedPoint`, `norm_apply_eq_eval_associatedPoint_of_isUnit`, `unique_point_norm_apply_le`, `ker_eq_ker_evalAlgHom_or_one_mem_span_ker`, `IsUniformAlgebra.apply_unit_eq_eval_associatedPoint`).
- [`Papers/arxiv_2605_04575/UniformAndRealSpectral.lean`](Papers/arxiv_2605_04575/UniformAndRealSpectral.lean): Corollary 3.2 (`IsUniformAlgebra.apply_eq_zero_or_eval_of_not_accPt_zero`), Lemma 3.3 (`apply_eq_zero_or_eval_of_isRealValued`), Remark 3.4 (`IsUniformAlgebra.eq_evalAlgHom_iff_forall_peaking_norm_eq_one`, `IsUniformAlgebra.isLinearMap_iff_forall_peaking_norm_eq_one`, `IsUniformAlgebra.peaking_apply_eq_zero_or_one_of_not_accPt_one`), Lemma 3.6 (`apply_eq_eval_of_mem_nonnegCone`, `apply_eq_eval_of_hasConj_mem`), Theorem 3.7 (`theorem_main1`), and Corollary 3.9 (`IsUniformAlgebra.exists_algHom_extends_of_isMultiplicativeSpectralOn`).
- [`Papers/arxiv_2605_04575/NormalSeparationSpectral.lean`](Papers/arxiv_2605_04575/NormalSeparationSpectral.lean): normal separation property `HasNormalSeparation`, strict peak-point theorem `HasNormalSeparation.exists_nonneg_strict_peaking` and `HasNormalSeparation.isPeakPoint`, Choquet boundary equality `HasNormalSeparation.choquetBoundary_eq_univ`, modulus-equality rigidity `HasNormalSeparation.apply_eq_eval_of_norm_apply_eq_eval`, and Theorem 3.10 (`theorem_main2`).
- [`Papers/arxiv_2605_04575/LipschitzAndContinuousAlgebras.lean`](Papers/arxiv_2605_04575/LipschitzAndContinuousAlgebras.lean): self-adjoint inverse-closed naturality criterion `isNatural_of_star_closed_inv_closed`, uniform algebra `continuousFunctionAlgebra` ($C(X)$), Lipschitz Banach function algebra `lipschitzFunctionAlgebra` ($\mathrm{Lip}(X)$), Choquet boundaries, Lemma 2.4 for $\mathrm{Lip}(X)$ (`lemma_mult_lip`), and `lipschitzFunctionAlgebra_hasBishopProperty`.
- [`Papers/arxiv_2605_04575/AbsolutelyContinuousAlgebra.lean`](Papers/arxiv_2605_04575/AbsolutelyContinuousAlgebra.lean): Banach function algebra `absolutelyContinuousAlgebra` ($\mathrm{AC}([0,1])$) under $\|f\| = \|f\|_{[0,1]} + \mathrm{var}(f)$, naturality, Choquet boundary, Lemma 2.4 for $\mathrm{AC}([0,1])$ (`lemma_mult_lip_ac`), and `absolutelyContinuousAlgebra_hasBishopProperty`.
- [`Papers/arxiv_2605_04575/ContDiffOneAndCorollaries.lean`](Papers/arxiv_2605_04575/ContDiffOneAndCorollaries.lean): Banach function algebra `contDiffOneAlgebra` ($C^1([0,1])$) under $\|f\| = \|f\|_{[0,1]} + \|f'\|_{[0,1]}$, naturality, normal separation (`contDiffOneAlgebra_hasNormalSeparation`), Corollary 3.8 (`cor_character_iff_of_bishop_hasConj`, `cor_continuousFunctionAlgebra`, `cor_lipschitzFunctionAlgebra`, `cor_absolutelyContinuousAlgebra`), Corollary 3.11 (`cor_contDiffOneAlgebra`), and concrete non-vacuity witnesses (`nonvacuity_witness_all_main_theorems`, `nonvacuity_witness_isolated_range_points`).

### Shared Library Foundations (`PaperLib`)

- `PaperLib.Analysis.BanachAlgebra.Maouche`: Maouche's theorem (`NormedAlgebra.maouche_exists_algHom_on_subgroup`, `NormedAlgebra.maouche_theorem`).
- `PaperLib.Analysis.BanachAlgebra.FunctionAlgebra`: Banach function algebras (`BanachFunctionAlgebra`), uniform closures, naturality, Choquet boundary, strong boundary, peaking functions, Browder's theorem (`BanachFunctionAlgebra.IsUniformAlgebra.strongBoundary_eq_choquetBoundary`), and the multiplicative Bishop lemma (`BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking`).
- `PaperLib.Analysis.BoundedVariation.BanachAlgebra.{Basic,Ring}`: total variation norm and Banach algebra structure on bounded-variation functions.

## Source-to-Lean Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 (`\label{Ma-th}`, Maouche's theorem) | `NormedAlgebra.maouche_theorem`, `NormedAlgebra.maouche_exists_algHom_on_subgroup` |
| Section 2: Banach function algebras, $\overline{A}$, naturality, $\mathrm{ch}(A)$, $\Theta(A)$, $P_{x_0}(A)$ | `BanachFunctionAlgebra`, `uniformClosure`, `IsNatural`, `choquetBoundary`, `strongBoundary`, `peakingFunctionsAt`, `isPeakPoint`, `strongBoundary_eq_choquetBoundary` |
| Section 2(i)–(iii): $C(X)$, $\mathrm{Lip}(X)$, $C^1([0,1])$, $\mathrm{AC}([0,1])$ | `continuousFunctionAlgebra`, `lipschitzFunctionAlgebra`, `contDiffOneAlgebra`, `absolutelyContinuousAlgebra` |
| Section 2 (peaking approximation at $\Theta(A)$) | `exists_peakingFunction_lt_of_mem_strongBoundary` |
| Lemma 2.1 | `norm_eval_eq_sInf_norm_mul_peaking_exp` |
| Lemma 2.2 & Remark 2.3(i) | `BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking`, `IsUniformAlgebra.hasBishopProperty` |
| Lemma 2.4 | `lemma_mult_lip`, `lemma_mult_lip_ac` |
| Section 3: $A_+$, $\sigma(f) = f(X)$, associated point $x_0$ | `nonnegCone`, `spectrum_eq_range`, `existsUnique_associatedPoint`, `associatedPoint`, `associatedPoint_spec`, `associatedPoint_unique` |
| Proposition 3.1(i)–(iii) | `norm_apply_le_eval_associatedPoint`, `norm_apply_eq_eval_associatedPoint_of_isUnit`, `unique_point_norm_apply_le`, `ker_eq_ker_evalAlgHom_or_one_mem_span_ker`, `IsUniformAlgebra.apply_unit_eq_eval_associatedPoint` |
| Corollary 3.2 | `IsUniformAlgebra.apply_eq_zero_or_eval_of_not_accPt_zero` |
| Lemma 3.3 | `apply_eq_zero_or_eval_of_isRealValued` |
| Remark 3.4 | `IsUniformAlgebra.eq_evalAlgHom_iff_forall_peaking_norm_eq_one`, `IsUniformAlgebra.isLinearMap_iff_forall_peaking_norm_eq_one`, `IsUniformAlgebra.peaking_apply_eq_zero_or_one_of_not_accPt_one` |
| Definition 3.5 (Bishop property) | `HasBishopProperty`, `IsUniformAlgebra.hasBishopProperty`, `lipschitzFunctionAlgebra_hasBishopProperty`, `absolutelyContinuousAlgebra_hasBishopProperty` |
| Lemma 3.6 | `apply_eq_eval_of_mem_nonnegCone`, `apply_eq_eval_of_hasConj_mem` |
| Theorem 3.7 | `theorem_main1` |
| Corollary 3.8 ($C(X)$, $\mathrm{Lip}(X)$, $\mathrm{AC}([0,1])$) | `cor_character_iff_of_bishop_hasConj`, `cor_continuousFunctionAlgebra`, `cor_lipschitzFunctionAlgebra`, `cor_absolutelyContinuousAlgebra` |
| Corollary 3.9 (subgroup extension) | `IsUniformAlgebra.exists_algHom_extends_of_isMultiplicativeSpectralOn` |
| Theorem 3.10 | `HasNormalSeparation`, `HasNormalSeparation.exists_nonneg_strict_peaking`, `HasNormalSeparation.isPeakPoint`, `HasNormalSeparation.choquetBoundary_eq_univ`, `HasNormalSeparation.apply_eq_eval_of_norm_apply_eq_eval`, `theorem_main2` |
| Corollary 3.11 ($C^1([0,1])$) | `cor_contDiffOneAlgebra` |
