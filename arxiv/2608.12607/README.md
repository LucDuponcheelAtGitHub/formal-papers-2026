# Formalization of `arXiv:2608.12607`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aishwarya P. Das and Durgesh Kumar, *"A Quantum Latin Square of Order Six with Cardinality 29"* (`arXiv:2608.12607`).

## Scope

All declarations live in `namespace Papers.arxiv_2608_12607` (building on `PaperLib.Combinatorics.Design.QuantumLatinSquare.OrderSixSpectrum`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

- **Unconditional results (Theorem 1.1, Propositions 2.3 and 3.1, Lemma 2.4, Appendix A):** The construction of the punctured orthonormal array $V_{29}$ in $\mathbb{R}^5$, its diagonal extension $\Phi_{29}$ to a real quantum Latin square of order $6$, the complete support and coordinate-ratio separation in Table 1, the ray-class characterization (`Phi29_ray_eq_iff`), `Phi29_card : Phi29.card = 29`, and `exists_real_qls6_card_29` are proved unconditionally. Likewise, the general ray lower bound $\mathrm{card}(\Phi) \ge n$, the $n + 1$ cardinality obstruction ($\mathrm{card}(\Phi) \ne n + 1$, Zhang–Wang–Ji 2026, Lemma 3.1), and the cyclic-shift realization of cardinality $6$ are proved unconditionally under standard Lean axioms.
- **Corollary 4.1 (`qlsSpectrum_six_eq`, `mem_qlsSpectrum_six_iff`):** Combines our unconditional cardinality-$29$ realization (`mem_qlsSpectrum_six_of_card_29`), the unconditional cardinality-$6$ realization (`six_mem_qlsSpectrum_six`), and the unconditional obstruction against cardinality $7$ (`seven_not_mem_qlsSpectrum_six`, `qlsSpectrum_six_subset`) with two explicit conditional hypotheses (see [Conditional Hypotheses](#conditional-hypotheses)) recording the constructions from the two cited unrefereed 2026 `arXiv` preprints (`QLS6_cardinality_29.tex:542-560`).

## Conditional Hypotheses

- `Papers.arxiv_2608_12607.ZhangLvCao2026Table6Hypothesis`: Y. Zhang, M. Lv, and H. Cao, *"On the possible cardinalities of quantum Latin squares"* (`arXiv:2607.19969v2`, Table 6, 2026; unrefereed preprint), asserting attainability of order-six quantum Latin squares for cardinalities $\{8,\ldots,22\} \cup \{24,26,28,30,31,33,34,36\}$ (cardinality $6$ is also listed in Table 6 and is proved unconditionally via `six_mem_qlsSpectrum_six`).
- `Papers.arxiv_2608_12607.Xu2026Order6CardinalitiesHypothesis`: Z. Xu, *"New cardinalities for quantum Latin squares of order six"* (`arXiv:2607.11800v3`, Theorems 3–7 and Corollary 1, 2026; unrefereed preprint), asserting attainability of order-six quantum Latin squares for cardinalities $\{23,25,27,32,35\}$.

## Module Map

- [`Papers/arxiv_2608_12607/Preliminaries.lean`](Papers/arxiv_2608_12607/Preliminaries.lean): Section 2 — `QuantumLatinSquare`, `IsReal`, `card`, `qlsSpectrum`, `PuncturedOrthonormalArray`, Proposition 2.3 (`diagonalExtension`, `diagonalExtension_card`, `diagonalExtension_isReal`), and Lemma 2.4 (`punctured_missing_column`, `punctured_missing_column_real`).
- [`Papers/arxiv_2608_12607/SeedBases.lean`](Papers/arxiv_2608_12607/SeedBases.lean): Section 3.2 — rational unit-circle parameters, normalization constants $N, \kappa$, seed bases $Y, Z, P, Q, R, S, U, W, H$, linking identity `key_WU` ($W + \kappa U = (N/\varphi) e_3$), orthogonal completion operator `completionPair` ($\mathcal{C}_z$), and oriented 3D cross product `cross134`.
- [`Papers/arxiv_2608_12607/Construction.lean`](Papers/arxiv_2608_12607/Construction.lean): Sections 3.3–3.4 — orthogonal completions $v_{12}, v_{42}, v_{15}, v_{45}, v_{13}, v_{10}, v_{43}, T, v_{53}, v_{20}, v_{21}, v_{30}, v_{31}, v_{40}, v_{41}$, symbolic compatibility factorization `compatibility_factor_general`, `DeltaConst_eq_zero`, `compatibility_factor`, `compatibility_eq_zero`, $v_{50}, v_{51}$, and off-diagonal array `V29Entry`.
- [`Papers/arxiv_2608_12607/Verification.lean`](Papers/arxiv_2608_12607/Verification.lean): Section 3.5 — proof of Proposition 3.1 (`V29 : PuncturedOrthonormalArray ℝ 6`), including the exact column-0 inner-product cancellations and column-1 recovery via `punctured_missing_column_real`, plus `Phi29 : QuantumLatinSquare 6` and `Phi29_isReal`.
- [`Papers/arxiv_2608_12607/Signatures.lean`](Papers/arxiv_2608_12607/Signatures.lean): Positive-scaled canonical representatives `rep28` over $\mathbb{Q}[\sqrt{481}]$ for all 28 off-diagonal ray classes, `offDiagLabel`, positive-scaling bridge `V29Entry_eq_pos_smul_rep28`, and projective support/ratio invariance lemmas.
- [`Papers/arxiv_2608_12607/Separation.lean`](Papers/arxiv_2608_12607/Separation.lean): Appendix A — label matrix `C29`, exact supports and coordinate ratios matching every row of Table 1, pairwise ray separation `rep28_prop_iff`, `V29_offDiagRayCard`, `Phi29_ray_eq_iff`, `Phi29_card`, and Theorem 1.1 (`exists_real_qls6_card_29`).
- [`Papers/arxiv_2608_12607/Spectrum.lean`](Papers/arxiv_2608_12607/Spectrum.lean): Section 4 — Corollary 4.1 (`mem_qlsSpectrum_six_iff`, `qlsSpectrum_six_eq`), conditional preprint predicates (`ZhangLvCao2026Table6Hypothesis`, `Xu2026Order6CardinalitiesHypothesis`), and unconditional order-six spectrum lemmas (`mem_qlsSpectrum_six_of_card_29`, `six_mem_qlsSpectrum_six`, `seven_not_mem_qlsSpectrum_six`, `qlsSpectrum_six_subset`).
- [`PaperLib/Combinatorics/Design/QuantumLatinSquare/OrderSixSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Design/QuantumLatinSquare/OrderSixSpectrum.lean): Reusable paper-independent projective ray-count bounds, the $n + 1$ obstruction (Zhang–Wang–Ji 2026), cyclic-shift realization, and order-six spectrum theorem.
- [Formalization Notes](#formalization-notes): Conditional preprint binders on Corollary 4.1 and symbolic factorization of Eq. (24).

## Source & Attribution

- **Title**: *A Quantum Latin Square of Order Six with Cardinality 29*
- **Author(s)**: Aishwarya P. Das, Durgesh Kumar
- **Copyright**: Copyright © 2026 Aishwarya P. Das, Durgesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12607 (`arXiv:2608.12607v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Aishwarya P. Das and Durgesh Kumar, *"A Quantum Latin Square of Order Six with Cardinality 29"*, `arXiv:2608.12607` (`QLS6_cardinality_29.tex`).

1. **Corollary 4.1 (`QLS6_cardinality_29.tex:542-560`):** The paper's proof of Corollary 4.1 (`mem_qlsSpectrum_six_iff`, `qlsSpectrum_six_eq`) relies on order-six quantum Latin square constructions from two unrefereed 2026 `arXiv` preprints (`ZhangLvCao2026` / `arXiv:2607.19969v2`, Table 6, and `Xu2026` / `arXiv:2607.11800v3`, Theorems 3–7 and Corollary 1). Because those external constructions are from unrefereed preprints rather than proved locally or peer-reviewed literature, Corollary 4.1 explicitly takes `ZhangLvCao2026Table6Hypothesis` and `Xu2026Order6CardinalitiesHypothesis` as `Prop` hypothesis binders covering the exact cardinality sets $\{8,\ldots,22\} \cup \{24,26,28,30,31,33,34,36\}$ and $\{23,25,27,32,35\}$ (`QLS6_cardinality_29.tex:551-557`), while `6 ∈ Spec(QLS(6))`, `29 ∈ Spec(QLS(6))`, `7 ∉ Spec(QLS(6))`, and `Spec(QLS(6)) ⊆ {6, 8, ..., 36}` are proved unconditionally.
2. **Compatibility factorization (`QLS6_cardinality_29.tex:405-408`, Eq. (24)):** The symbolic factorization $a_1 b_2 - a_2 b_1 = \alpha \Delta / (\varphi^2 r_{13} r_{43} \rho_{20} \rho_{30})$ is proved for arbitrary real parameters satisfying the five unit-circle identities and nonzero denominators in `compatibility_factor_general`, and instantiated at the concrete rational parameters of Eq. (2) (`QLS6_cardinality_29.tex:233-241`) in `compatibility_factor` and `compatibility_eq_zero`.
