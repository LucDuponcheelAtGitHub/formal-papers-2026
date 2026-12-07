# Formalization of *On systematicity of linear function-correcting codes* (`arXiv:2608.29389v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All definitions, propositions, lemmas, theorems, corollaries, and worked examples in Duy Ho, *"On systematicity of linear function-correcting codes"* (`arXiv:2608.29389v1`), formalized cleanly as stated.

## Source & Attribution

- **Title**: *On systematicity of linear function-correcting codes*
- **Author(s)**: Duy Ho
- **Copyright**: Copyright © 2026 Duy Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29389 (`arXiv:2608.29389v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and worked examples in Duy Ho, *"On systematicity of linear function-correcting codes"* (`arXiv:2608.29389v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2608_29389` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `TauCeti.HasLinearCodeParams`, `TauCeti.minLinearCodeLength`, `TauCeti.monomialEquiv`, `Projectivization`, `Module.Basis`, `Nat.clog`, and the Singleton and residual Griesmer bounds).

## Module Map

- [`Papers/arxiv_2608_29389.lean`](Papers/arxiv_2608_29389/) — Umbrella module importing all components below.
- [`Defs.lean`](Papers/arxiv_2608_29389/Defs.lean) — Encodings (`IsEncoding`), generator matrices (`genMatrix`), systematic encodings (`IsSystematic`), function-separation distance (`funcSepDist`), `(f, t)`-function-correcting codes (`IsFunctionCorrectingCode`), optimal redundancies (`optFCCRedundancy`, `optFreeLinRedundancy`, `optSysLinRedundancy`), error-recovery criterion (`exists_decoder_iff_le_funcSepDist`), fiber/kernel invariance (`funcSepDist_eq_of_fiber_iff`, `funcSepDist_eq_of_ker_eq`), and UEP separation parameters (`outputSep`, `inputSep`, `matrixInputSep`, `compProj`, `compSep`).
- [`UEPCorrespondence.lean`](Papers/arxiv_2608_29389/UEPCorrespondence.lean) — Section 3 correspondence between function-separation distance and unequal error protection: output-coordinate UEP (`funcSepDist_comp_eval_eq_outputSep`), input-coordinate UEP (`funcSepDist_coord_eq_inputSep`, `funcSepDist_coord_eq_matrixInputSep`), block-projection UEP (`funcSepDist_blockProj_eq_iInf_inputSep`), component UEP (`funcSepDist_compProj_eq_compSep`), kernel relative minimum distance formula (`funcSepDist_eq_relMinDist`), linear FCC decoding criterion (`isFunctionCorrectingCode_iff_relMinDist`), and adapted-basis factorization (`funcSepDist_eq_iInf_matrixInputSep`).
- [`FreeExact.lean`](Papers/arxiv_2608_29389/FreeExact.lean) — Section 4 free vs. systematic redundancy comparison (`optFCCRedundancy_le_optSysLinRedundancy`, `optFreeLinRedundancy_le_optSysLinRedundancy`), van Gils monotonicity bounds (`minSepLength_append_le`, `le_minSepLength_drop_last`), exact characterization of optimal free linear redundancy via minimum linear code length (`exists_linearEncoding_sep_iff_hasLinearCodeParams`, `optFreeLinRedundancy_eq`), systematic lower bound (`minLinearCodeLength_sub_le_optSysLinRedundancy`), and rank-one optimality (`optSysLinRedundancy_rank_one`, `optFCCRedundancy_rank_one`).
- [`SystematicityGap.lean`](Papers/arxiv_2608_29389/SystematicityGap.lean) — Singleton and Griesmer lower bounds on free and systematic linear redundancies (`redundancy_ge_sub_one_and_griesmerBound_le`), monomial equivalence invariance of systematic redundancy (`IsMonomialEquivFun`, `optSysLinRedundancy_eq_of_isMonomialEquivFun`), and exact zero-gap characterization when `ker(f)` is spanned by a subset of the distinguished basis (`optSysLinRedundancy_eq_of_ker_eq_span_basis`).
- [`SmallSeparations.lean`](Papers/arxiv_2608_29389/SmallSeparations.lean) — Section 5 exact redundancy formulas for small separation `d ∈ {1, 2}` (`optFreeLinRedundancy_one_eq_zero`, `optSysLinRedundancy_one_eq_zero`, `optSysLinRedundancy_two_eq_one_and_optFreeLinRedundancy_two_eq_one`), projective coordinate number `ν_E(f)` (`projCoordNum`) and its kernel/monomial invariance (`projCoordNum_eq_of_ker_eq`, `projCoordNum_eq_of_isMonomialEquivFun`), free distance-3 exact formula (`optFreeLinRedundancy_three_eq`), parity-check row characterization (`row_parity_conditions_of_three_le_funcSepDist`), systematic distance-3 exact formula (`optSysLinRedundancy_three_eq`), and necessary and sufficient condition for zero gap at `d = 3` (`optSysLinRedundancy_three_eq_optFreeLinRedundancy_iff`).
- [`UnboundedGap.lean`](Papers/arxiv_2608_29389/UnboundedGap.lean) — Section 5 worked examples at `d = 3`: binary non-coordinate kernel example (`noncoordEqualityFun`, `noncoordEquality_redundancies`, `noncoordEquality_ker_ne_span_basis`), ternary strict-gap example (`strictGapFun`, `strictGap_redundancies`), and construction of surjective linear maps over every finite field `𝔽_q` with arbitrarily large systematicity gap `r_{f,E}^{sys,lin}(3) - r_f^{free,lin}(3) ≥ l - 1 - ⌈log_q l⌉` (`exists_surjective_linear_systematicity_gap`, `exists_unbounded_systematicity_gap`).
