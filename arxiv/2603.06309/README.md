# Quasi-twisted codes and their connection with additive constacyclic codes over finite fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kanat Abdukhalikov and Gyanendra K. Verma, *Quasi-twisted codes and their connection with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical adjustments and generalizations made during the formalization of Kanat Abdukhalikov and Gyanendra K. Verma, *Quasi-twisted codes and their connection with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`, compiled source `Quasi-twisted_codes.tex`).

1. **Theorem 9.7 ($\mathbb{F}_{q^2}$ vs. $\mathbb{F}_{q^l}$ typo, Section 9)**: The final sentence of Theorem 9.7 writes "over $\mathbb{F}_{q^2}$" where "over $\mathbb{F}_{q^l}$" is intended. In [`AdditiveGeneral.lean`](Papers/arxiv_2603_06309/AdditiveGeneral.lean), `traceHermitianInner_phiBasis_of_symplectic`, `traceHermitianDual_additiveCodeMapPhi_of_symplectic`, `exists_symplecticBasis_traceHermitian_of_char_two`, and `exists_symplecticBasis_traceHermitian_of_finite` are formalized over the intended general extension $\mathbb{F}_{q^l} / \mathbb{F}_q$ with $l = 2r$.

2. **Theorem 8.6 and Corollary 8.7 ($\mathrm{Tr}(w_1^2)$ vs. $\mathrm{Tr}(w_2^2)$ typo, Section 8)**: The statements of Theorem 8.6 and Corollary 8.7 write $\mathrm{Tr}(w_1^2) = \epsilon$ where $\mathrm{Tr}(w_2^2) = \epsilon$ (with $\mathrm{Tr}(w_1^2) = 1$) is intended. In [`AdditiveIndexTwo.lean`](Papers/arxiv_2603_06309/AdditiveIndexTwo.lean), `traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith`, `traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith`, and `traceEuclideanDual_additiveGenPairCode_of_isAlmostSelfDualBasisWith` use the intended `IsAlmostSelfDualBasisWith w ε` hypothesis (`Tr(w 0^2) = 1` and `Tr(w 1^2) = ε`).

3. **Hermitian trace bases (Propositions 8.11 and 9.4; Equations (8.1) and (9.1))**: In `arXiv:2603.06309v2`, Equation (8.1) sets $\epsilon = 1$ when $q \equiv 3 \pmod 4$ and a non-square $\eta$ when $q \equiv 1 \pmod 4$, and Equation (9.1) sets $\epsilon = 1$ when $q \equiv 3 \pmod 4$ and $r$ is odd and $\eta$ otherwise. These are formalized faithfully as `exists_hermitianTraceBasis_fin_two` and `exists_hermitianTraceBasis` in [`HermitianTraceBases.lean`](Papers/arxiv_2603_06309/HermitianTraceBases.lean), alongside `not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one` and `not_exists_hermitianTraceBasis_nonsquare_when_not_isSquare_neg_one_pow` confirming that no non-square diagonal entry $\epsilon$ exists when $(-1)^r$ is a non-square.

4. **Removed unused coprimality hypotheses**: Lemma 4.7 (`finrank_codeOfSingleGen`), Theorem 4.8 (`euclideanDualQT2_codeOfSingleGen`), Theorem 5.2 (`symplecticDualQT2_codeOfSingleGen`), Theorem 6.5 (`hermitianDualQT2_codeOfSingleGen`), and Theorem 7.4 (`codeOfGenPair_le_cast_euclideanDualQT2_lower_iff`) are proved without requiring $\gcd(m, q) = 1$ (or divisibility of $f_{11}, f_{22}$ in Theorem 7.4), while the coprime specializations of Theorems 3.2 and 4.6 are also provided.

## Source & Attribution

- **Title**: *Quasi-twisted codes and their connection with additive constacyclic codes over finite fields*
- **Author(s)**: Kanat Abdukhalikov, Gyanendra K. Verma
- **Copyright**: Copyright © 2026 Kanat Abdukhalikov, Gyanendra K. Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06309 (`arXiv:2603.06309v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Computational parameter tables**: All sound algebraic code constructions, canonical generator conditions, dimensions, dual generator formulas, self-orthogonality/CSS criteria, and algebraic identities in Examples 3.1, 4.8, 5.3, 6.6, 7.1–7.4, and 9.8 are formally verified. Empirical MAGMA distance computations and Grassl BKLC/optimal code-table comparisons (in Examples 4.8, 6.6, 7.1, 7.4, 9.8 and Tables 1–3) are external computational citations not asserted as theorems.

## Module Architecture & Section Mapping

All declarations live strictly inside `namespace Papers.arxiv_2603_06309` and reuse canonical carriers (`ConstacyclicCode`, `TauCeti.IsQuasiTwistedCode`, `Submodule.euclideanDual`, `RingEquiv.galoisDual`, `TauCeti.symplecticForm`, `TauCeti.symplecticDual`, `TauCeti.symplecticWeight`, `hammingNorm`, `Set.hammingMinDist`, `GaloisField`, `ZMod`, `LinearMap.BilinForm`, `IntermediateField`).

| Source Section | Formalized Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 | Quotient ring $R = F[x]/\langle x^m - \lambda \rangle$, interleaved shift isomorphism with `IsQuasiTwistedCode` | [`QuotientRing.lean`](Papers/arxiv_2603_06309/QuotientRing.lean) |
| Section 3, Lemma 4.7 | Canonical generator pairs, Theorems 3.1 & 3.2, Remark 3.1, Example 3.1, Lemma 4.7 | [`Structure.lean`](Papers/arxiv_2603_06309/Structure.lean) |
| Sections 4 & 5 | Reciprocal $t^*$, twisted reflection $t^\circ$, Lemmas 4.1, 4.2 & 4.3, Proposition 4.4, Equation (5.1) | [`EuclideanSymplecticInner.lean`](Papers/arxiv_2603_06309/EuclideanSymplecticInner.lean) |
| Sections 4 & 5 | Theorems 4.5, 4.6, 4.8, 5.1, 5.2, Examples 4.8 & 5.3 over $\mathbb{F}_5$ | [`EuclideanSymplecticDuals.lean`](Papers/arxiv_2603_06309/EuclideanSymplecticDuals.lean) |
| Section 6 | Conjugate reciprocal $\overline{t}^*$, Definition 6.1, Lemmas 6.1 & 6.2, Proposition 6.3 | [`HermitianInner.lean`](Papers/arxiv_2603_06309/HermitianInner.lean) |
| Section 6 | Theorems 6.4 & 6.5, Example 6.6 over $\mathbb{F}_4$ | [`HermitianDuals.lean`](Papers/arxiv_2603_06309/HermitianDuals.lean) |
| Section 7 | Theorems 7.1, 7.2, 7.3, 7.4 | [`SelfOrthogonality.lean`](Papers/arxiv_2603_06309/SelfOrthogonality.lean) |
| Section 7 | Examples 7.1–7.4 over $\mathbb{F}_3$ and characteristic $2$ | [`SelfOrthogonalityExamples.lean`](Papers/arxiv_2603_06309/SelfOrthogonalityExamples.lean) |
| Sections 8 & 9 (Artin forms) | Lemmas 8.10 & 9.3: orthonormal vs. diagonal-$(1, \dots, 1, \epsilon)$ symmetric bilinear bases | [`ArtinClassification.lean`](Papers/arxiv_2603_06309/ArtinClassification.lean) |
| Sections 8 & 9 (Trace bases) | Lemma 8.5: Frobenius Moore determinant, almost self-dual and self-dual basis existence | [`TraceBases.lean`](Papers/arxiv_2603_06309/TraceBases.lean) |
| Sections 8 & 9 ($\mathcal{B}_{2r}$ forms) | Propositions 8.11 & 9.4 (Equations (8.1) & (9.1)), Proposition 9.6 (Equation (9.2)) | [`HermitianTraceBases.lean`](Papers/arxiv_2603_06309/HermitianTraceBases.lean) |
| Sections 8 & 9 (Bridge) | Definitions 8.1 & 9.1, Lemma 8.1, Remark 8.1 (symplectic/Hamming isometry), trace inner products & duals | [`AdditiveInner.lean`](Papers/arxiv_2603_06309/AdditiveInner.lean) |
| Section 8 | Theorem 8.2, Remarks 8.2 & 8.3, Corollaries 8.3, 8.4, 8.7, 8.9, 8.13, 8.15, Theorems 8.6, 8.8, 8.12, 8.14, Equation (8.2) | [`AdditiveIndexTwo.lean`](Papers/arxiv_2603_06309/AdditiveIndexTwo.lean) |
| Section 9 | Theorems 9.1, 9.2, 9.5, 9.7, Example 9.8 over $\mathbb{F}_4$ | [`AdditiveGeneral.lean`](Papers/arxiv_2603_06309/AdditiveGeneral.lean) |
