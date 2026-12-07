# Formalization of *Quantum MDS codes from complements of unions of finite-field subsets* (`arXiv:2609.09943v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Quantum MDS codes from complements of unions of finite-field subsets*
- **Author(s)**: Naihong Hu, Hong Ji
- **Copyright**: Copyright © 2026 Naihong Hu, Hong Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09943 (`arXiv:2609.09943v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All 26 numbered lemmas, propositions, theorems, and corollaries of Sections 2–4, Tables 1 and 2, and the Appendix A family comparisons (`R3`–`R23`) are formalized over canonical shared types from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Classical GRS codes, Hermitian duals, and MDS characterization**: built directly on `TauCeti.LinearCode`, `TauCeti.IsMDS`, `TauCeti.grsCode`, `TauCeti.grsNodalUnit`, `Submodule.euclideanDual`, `TauCeti.shorten`, `TauCeti.reindex`, and [`PaperLib/InformationTheory/Coding/HermitianDual.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/HermitianDual.lean) (`FiniteField.qFrobeniusEquiv`, `CodingTheory.hermitianInner`, `Submodule.hermitianDual`, `Submodule.IsHermitianSelfOrthogonal`, together with the fixed subfield `fqSubfield`).
- **Multipartite qudit quantum codes and Weyl–Heisenberg stabilizer construction**: built on the canonical Hilbert space `QuantumInformation.QuditSpace` ([`PaperLib/InformationTheory/ConstacyclicQMDS/QuantumCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/ConstacyclicQMDS/QuantumCode.lean)) and the reusable qudit coding module [`PaperLib/InformationTheory/Coding/QuditCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/QuditCode.lean) (`QuantumInformation.quditLocalOp`, `QuantumInformation.IsQuditQuantumCode`, `QuantumInformation.IsPureQuditQuantumCode`, `QuantumInformation.IsPureQuditQuantumMDS`, Quantum Singleton Bound, pure MDS propagation, and bridges to `QuantumInformation.DetectsQuantumErrors`, `QuantumInformation.IsQuantumCodeQary`, and `QuantumInformation.IsQuantumMDS`) paired with `WeylHeisenberg.rootOfUnity`.
- **Concrete finite-field non-vacuity benchmarks**: joint satisfiability and strict-improvement benchmarks are verified unconditionally on `GaloisField 11 2`, `GaloisField 13 2`, and `GaloisField 37 2`.

## Module Map

| File | Paper Coverage |
| :--- | :--- |
| [`Papers/arxiv_2609_09943.lean`](Papers/arxiv_2609_09943/) | Top-level module exporting the full paper formalization |
| [`Defs.lean`](Papers/arxiv_2609_09943/Defs.lean) | Section 2: `𝔽_{q^2}/𝔽_q` Frobenius, trace/norm, primitive orders, Lemma 2.1, Proposition 2.2 |
| [`ComplementConstruction.lean`](Papers/arxiv_2609_09943/ComplementConstruction.lean) | Section 3.1: complement Lagrange weights, union-vanishing factorization, Lemmas 3.1–3.2, Theorem 3.3, Lemma 3.4 |
| [`CosetIntersections.lean`](Papers/arxiv_2609_09943/CosetIntersections.lean) | Section 3.2 (Part 1): cosets `M_δ`, norm fibers `𝒰_ν`, squares/nonsquares, `U_0`/`U_1`, Lemma 3.5 |
| [`TraceVanishing.lean`](Papers/arxiv_2609_09943/TraceVanishing.lean) | Section 3.2 (Part 2): anti-Frobenius coordinates, trace lines `L_c`/`K_e`, Proposition 3.6, Lemmas 3.7–3.8 |
| [`TwoSubsetFamilies.lean`](Papers/arxiv_2609_09943/TwoSubsetFamilies.lean) | Sections 3.3–3.5: Hermitian self-orthogonal GRS Families I–III (Theorems 3.9–3.11) |
| [`ThreeSubsetFamilies.lean`](Papers/arxiv_2609_09943/ThreeSubsetFamilies.lean) | Sections 3.6–3.7: Hermitian self-orthogonal GRS Families IV–V (Theorems 3.12–3.13) |
| [`WeylStabilizer.lean`](Papers/arxiv_2609_09943/WeylStabilizer.lean) | Section 4.0: Eq. (1) Quantum Singleton Bound, Weyl–Heisenberg stabilizer projector, Theorem 4.1, pure MDS propagation |
| [`QuantumFamilies.lean`](Papers/arxiv_2609_09943/QuantumFamilies.lean) | Sections 4.1–4.2: Corollary 4.2 & Table 1, trace-map families `R3`–`R4`, Proposition 4.3, Corollary 4.4 |
| [`LinearComparisons.lean`](Papers/arxiv_2609_09943/LinearComparisons.lean) | Section 4.3 (Part 1): Li–Liu–Jiang families `R21`–`R23`, Proposition 4.5, Corollary 4.6 |
| [`InfiniteSubfamilies.lean`](Papers/arxiv_2609_09943/InfiniteSubfamilies.lean) | Section 4.3 (Part 2): Corollaries 4.7–4.8, Table 2 rows 1–5, `GaloisField 11 2` benchmark |
| [`CosetComparisons.lean`](Papers/arxiv_2609_09943/CosetComparisons.lean) | Section 4.4 (Part 1): Proposition 4.9 (`congruenceDelta`), coset families `R5`–`R16`, Corollary 4.10 |
| [`CosetSecondFamily.lean`](Papers/arxiv_2609_09943/CosetSecondFamily.lean) | Section 4.4 (Part 2): `R17`–`R20` length bounds, Corollary 4.11, `GaloisField p 2` (`p = 11, 13, 37`) benchmarks |

## Main Source-to-Lean Correspondence

- **Section 2 (`hu-ji-2026.tex`, lines 113–187)**:
  - Lemma 2.1 ↔ `mem_hermitianDual_grsCode_iff`
  - Proposition 2.2 ↔ `exists_hermitianSelfOrthogonal_grsCode_of_poly`
- **Section 3 (`hu-ji-2026.tex`, lines 189–742)**:
  - Lemmas 3.1–3.2, Theorem 3.3, Lemma 3.4 ↔ `lagrangeCoeff_compl`, `exists_monic_vanishingPoly_biUnion_factor`, `exists_hermitianSelfOrthogonal_grsCode_general`, `exists_hermitianSelfOrthogonal_grsCode_coset_product`
  - Lemma 3.5, Proposition 3.6, Lemmas 3.7–3.8 ↔ `card_normFiberU_inter_cosetM_of_square_even`, `isSquare_of_mem_normFiberU_iff`, `traceFiberL_inter_twistedTraceFiberK`, `card_traceFiberL_inter_normFiberU`, `card_twistedTraceFiberK_inter_normFiberU`, `separable_basic_vanishing_polynomials`
  - Theorems 3.9–3.13 ↔ `exists_first_family_hermitianSelfOrthogonal_grsCode` through `exists_fifth_family_hermitianSelfOrthogonal_grsCode`
- **Section 4 & Appendix A (`hu-ji-2026.tex`, lines 744–1315)**:
  - Eq. (1) & Theorem 4.1 ↔ `quantum_singleton_bound_fqSubfield`, `exists_isPureQuditQuantumMDS_of_hermitianSelfOrthogonal_isMDS`, `existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS`, `existsPureQuantumMDS_propagation`
  - Corollary 4.2 & Table 1 ↔ `IsAdmissibleTable1Params`, `exists_first_quantum_mds_family` through `exists_fifth_quantum_mds_family`
  - Proposition 4.3, Corollary 4.4 (`R3`–`R4`) ↔ `IsFWFTraceSubspaceParams`, `IsFWFTraceNormParams`, `fwf_trace_subspace_dist_bound`, `fwf_trace_norm_dist_bound`, `IsAdmissibleTable1Params.trace_comparison_improvement`
  - Proposition 4.5, Corollary 4.6, Corollary 4.7, Corollary 4.8 & Table 2 (`R21`–`R23`) ↔ `llj_max_dist_iff`, `lljMaxDist`, `IsAdmissibleTable1Params.llj_comparison`, `second_family_llj_comparison`, `infinite_subfamily_row1` through `infinite_subfamily_row5`
  - Proposition 4.9, Corollary 4.10, Corollary 4.11 (`R5`–`R20`) ↔ `congruenceDelta`, `propagation_window_congruence_bound`, `IsCosetFamilyR5ToR16Params.dist_le_congruenceDelta`, `IsAdmissibleTable1Params.coset_explicit_improvement`, `not_isCosetFamilyR17ToR20Params_of_gt_half`, `second_coset_family_improvement`

## Formalization Notes

None.

## Verification

All modules compile without warnings under `warningAsError = true` and verify under the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
