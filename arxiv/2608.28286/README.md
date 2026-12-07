# Norm Principles for $\mathrm{GO}(q)$ and $\mathrm{Spin}(q)$ (`arXiv:2608.28286`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyabrata Mandal, *"Norm Principles for ${\rm GO}(q)$ and ${\rm Spin}(q)$"* (`arXiv:2608.28286`, published in *Global and Stochastic Analysis*, 11(3), 2024, DOI `10.64837/GSA.11.3.5`; compiled source `sn-article.tex`).

## Formalization Notes

Source: Priyabrata Mandal, *"Norm Principles for ${\rm GO}(q)$ and ${\rm Spin}(q)$"* (`arXiv:2608.28286`, DOI `10.64837/GSA.11.3.5`, *Global and Stochastic Analysis*, 11(3), 2024; compiled file `sn-article.tex`, no `vN` revision suffix recorded in `SOURCE_LICENSE.txt`).

### 1. Remark 3.5 (`sn-article.tex:458`, `arXiv:2608.28286`): Image of the spinor norm on $\Gamma^+(V, q)$

- **Statement in source (`sn-article.tex:458`)**: *"The image of ${\rm Sn}_F$ in $F^\times$ consists of the products of non-zero values of the quadratic form $q$."*
- **Note**: Because elements of the even Clifford group $\Gamma^+(V, q)$ are products of an **even** number of anisotropic vectors in $V$, the image of ${\rm Sn}_F : \Gamma^+(V, q) \to F^\times$ consists specifically of products of an **even** number of nonzero values of $q$, i.e., $\bigcup_{k \ge 0} D^{2k}(q)$, rather than arbitrary products of nonzero values of $q$.
- **Counterexample**: Take the 1-dimensional regular real quadratic form $q = \langle -1 \rangle_{\mathbb{R}}$ (`Papers.arxiv_2608_28286.negSqReal`), verified nondegenerate in `Papers.arxiv_2608_28286.nondegenerate_negSqReal`. Every nonzero value of $q$ is negative, and $-1 \in D(q)$ is a length-1 product of nonzero values (`Papers.arxiv_2608_28286.neg_one_mem_unitValueSet_negSqReal`), whereas every even-length product of values in $D(q)$ is positive; hence $-1 \notin \mathrm{im}({\rm Sn}_{\mathbb{R}})$, proved under standard Lean axioms in `Papers.arxiv_2608_28286.neg_one_not_mem_range_evenCliffordSpinorNorm_negSq`.
- **Adjusted formulation & downstream impact**: The exact image characterization $\mathrm{im}({\rm Sn}_F) = \bigcup_{k \ge 0} D^{2k}(q)$ is proved in `Papers.arxiv_2608_28286.range_evenCliffordSpinorNorm`. The downstream conclusion of Remark 3.5 — that the norm principle holds for ${\rm Sn} : \Gamma^+(V, q) \to \mathbb{G}_m$ — remains unconditionally true and is proved in `Papers.arxiv_2608_28286.normPrincipleHolds_evenCliffordSpinorNorm`: for any finite extension $K/F$ of degree $n$, applying Theorem 3.4 (Knebusch's norm principle) to a product of $2k$ values in $D(q_K)$ yields a product of $2kn$ values in $D(q)$, which again has even length $2(kn)$ and therefore lies in $\mathrm{im}({\rm Sn}_F)$.

## Source & Attribution

- **Title**: *Norm Principles for ${\rm Go}(q)$ and ${\rm Spin}(q)$*
- **Author(s)**: Priyabrata Mandal
- **Copyright**: Copyright © 2026 Priyabrata Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28286 (`arXiv:2608.28286v1`); DOI: https://doi.org/10.64837/GSA.11.3.5; Global and Stochastic Analysis, 11(3), 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, remark, equation, and example in `sn-article.tex` (Sections 1–3) is formalized in `namespace Papers.arxiv_2608_28286` and exported via `Papers/arxiv_2608_28286.lean`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjecture assumptions.
- One minor imprecision in Remark 3.5 (`sn-article.tex:458`, omitting "an even number of" in describing the image of the spinor norm on $\Gamma^+(V, q)$) is documented in `## Formalization Notes` together with a formalized counterexample on $\langle -1 \rangle_{\mathbb{R}}$ and the exact characterization $\mathrm{im}(\mathrm{Sn}_F) = \bigcup_{k \ge 0} D^{2k}(q)$, from which the norm principle for $\mathrm{Sn}$ follows as stated.
- Note on source version: `SOURCE_LICENSE.txt` carries no `vN` revision suffix (`arXiv:2608.28286`); the source corresponds to the 2024 *Global and Stochastic Analysis* publication (`DOI:10.64837/GSA.11.3.5`).

## Module Map

| Module | Paper Section | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2608_28286.lean` | Umbrella | Re-exports `Preliminaries`, `Scharlau`, `Knebusch` |
| `Papers/arxiv_2608_28286/Preliminaries.lean` | Sections 1–2 | `NormPrincipleHolds`, `fieldNormUnit`, `mem_unitValueSet_iff_sq_mul` (Lemma 2.1), `inv_mem_unitValueSet`, `unitValueSet_eq_biUnion_squareCosets`, `IsGroupForm` (Remark 2.2), `wittRing_rankOne_add_neg` (Eq. ), `wittRingEquivAnisotropic` (Theorem 2.4), `square_le_similarityFactorGroup`, `mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero`, `unitValueSetPow` ($D^m(q)$) |
| `Papers/arxiv_2608_28286/Scharlau.lean` | Section 3.1 | `finrank_scharlauTransfer`, `frobeniusReciprocityIsometryEquiv` / `frobeniusReciprocity_equivalent` / `frobeniusReciprocity_wittRing` (Theorem 3.1), `scharlauFunctional`, `scharlauTransfer_oneFoldPfister_eq_norm` (Eq. ), `scharlau_norm_principle` / `scharlau_norm_principle_image` (Theorem 3.2), `normPrincipleHolds_similitudeGroup` (Remark 3.3), `normPrincipleHolds_similitudeGroup_rat_example` |
| `Papers/arxiv_2608_28286/Knebusch.lean` | Section 3.2 | `sumThreeSquaresRat`, `one_two_invTwo_fourteen_mem_unitValueSet_sumThreeSquaresRat`, `seven_not_mem_unitValueSet_sumThreeSquaresRat`, `not_isGroupForm_sumThreeSquaresRat` (Example), `knebusch_norm_principle` (Theorem 3.4), `evenCliffordGroup` ($\Gamma^+(V, q)$), `evenCliffordSpinorNorm` ($\mathrm{Sn}$), `ker_evenCliffordSpinorNorm_equiv_spinGroup` ($\ker\mathrm{Sn} \cong \mathrm{Spin}(V, q)$), `range_evenCliffordSpinorNorm`, `negSqReal`, `nondegenerate_negSqReal`, `neg_one_mem_unitValueSet_negSqReal`, `neg_one_not_mem_range_evenCliffordSpinorNorm_negSq`, `normPrincipleHolds_evenCliffordSpinorNorm` (Remark 3.5) |

## Paper-to-Lean Correspondence

- **Section 1, Equation (1) (`sn-article.tex:129-145`)**: `Papers.arxiv_2608_28286.NormPrincipleHolds`, `Papers.arxiv_2608_28286.normPrincipleHolds_iff_image_subset`, `Papers.arxiv_2608_28286.fieldNormUnit`.
- **Lemma 2.1 (`sn-article.tex:228-234`)**: `Papers.arxiv_2608_28286.mem_unitValueSet_iff_sq_mul`.
- **Remark 2.2 (`sn-article.tex:235-239`)**: `Papers.arxiv_2608_28286.unitValueSet_eq_biUnion_squareCosets`, `Papers.arxiv_2608_28286.IsGroupForm`, `Papers.arxiv_2608_28286.inv_mem_unitValueSet`.
- **Definition 2.3 (`sn-article.tex:285-289`)**: Canonical Witt-Grothendieck ring `TauCeti.WittGrothendieckRing` and Witt ring `TauCeti.WittRing`.
- **Theorem 2.4 & Eq. (`sn-article.tex:291-300`)**: `Papers.arxiv_2608_28286.wittRing_rankOne_add_neg`, `Papers.arxiv_2608_28286.neg_wittClass_rankOne`, `Papers.arxiv_2608_28286.wittRing_exists_eq_wittClass`, `Papers.arxiv_2608_28286.wittRingEquivAnisotropic`.
- **Transfer dimension (`sn-article.tex:312`)**: `Papers.arxiv_2608_28286.finrank_scharlauTransfer`.
- **Theorem 3.1 (Frobenius reciprocity, `sn-article.tex:318-324`)**: `Papers.arxiv_2608_28286.frobeniusReciprocityIsometryEquiv`, `Papers.arxiv_2608_28286.frobeniusReciprocity_equivalent`, `Papers.arxiv_2608_28286.frobeniusReciprocity_wittRing`.
- **Eq. (`sn-article.tex:332-337`)**: `Papers.arxiv_2608_28286.scharlauFunctional`, `Papers.arxiv_2608_28286.scharlauTransfer_oneFoldPfister_eq_norm`.
- **Similarity factor group $G(q)$ (`sn-article.tex:350-353`)**: Canonical `QuadraticMap.similarityFactorGroup` (`PaperLib.LinearAlgebra.QuadraticForm.Round`), `Papers.arxiv_2608_28286.square_le_similarityFactorGroup`, `Papers.arxiv_2608_28286.mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero`.
- **Theorem 3.2 (Scharlau's norm principle, `sn-article.tex:356-387`)**: `Papers.arxiv_2608_28286.scharlau_norm_principle`, `Papers.arxiv_2608_28286.scharlau_norm_principle_image`.
- **Remark 3.3 ($\mathrm{GO}(q)$ norm principle, `sn-article.tex:389-391`)**: Canonical `QuadraticMap.generalOrthogonalGroup` and `QuadraticMap.similitudeMultiplier` (`PaperLib.LinearAlgebra.QuadraticForm.Similitude`), `Papers.arxiv_2608_28286.normPrincipleHolds_similitudeGroup`.
- **Non-group-form example (`sn-article.tex:398`)**: `Papers.arxiv_2608_28286.sumThreeSquaresRat`, `Papers.arxiv_2608_28286.one_two_invTwo_fourteen_mem_unitValueSet_sumThreeSquaresRat`, `Papers.arxiv_2608_28286.seven_not_mem_unitValueSet_sumThreeSquaresRat`, `Papers.arxiv_2608_28286.not_isGroupForm_sumThreeSquaresRat`.
- **Theorem 3.4 (Knebusch's norm principle, `sn-article.tex:402-454`)**: `Papers.arxiv_2608_28286.knebusch_norm_principle`.
- **Remark 3.5 (Even Clifford group, spinor norm, and $\mathrm{Spin}(q)$, `sn-article.tex:457-459`)**: `Papers.arxiv_2608_28286.evenCliffordGroup`, `Papers.arxiv_2608_28286.evenCliffordSpinorNorm`, `Papers.arxiv_2608_28286.ker_evenCliffordSpinorNorm_equiv_spinGroup`, `Papers.arxiv_2608_28286.range_evenCliffordSpinorNorm`, `Papers.arxiv_2608_28286.normPrincipleHolds_evenCliffordSpinorNorm`.
