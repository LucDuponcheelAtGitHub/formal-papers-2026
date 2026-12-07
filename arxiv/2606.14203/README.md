# Practical Low-Weight Codes for Energy-Efficient Bus Encoding (`arXiv:2606.14203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, encoding/decoding schemes, probability
distributions, closed-form expected Hamming distance identities, and encoding complexity expressions
in Lorenzo Valentini and Marco Chiani, *Practical Low-Weight Codes for Energy-Efficient Bus
Encoding*, `arXiv:2606.14203v1`. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Source & Attribution

- **Title**: *Practical Low-Weight Codes for Energy-Efficient Bus Encoding*
- **Author(s)**: Lorenzo Valentini, Marco Chiani
- **Copyright**: Copyright © 2026 Lorenzo Valentini, Marco Chiani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14203 (`arXiv:2606.14203v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

Every mathematical construction, exact analytical expectation, approximation formula, and
elementary-operation complexity formula in Sections II–IV of `arXiv:2606.14203v1` is formalized in
`namespace Papers.arxiv_2606_14203` under standard Lean axioms. Monte Carlo simulation curves in
Section IV (Figures 3–4) and the background asymptotic entropy remark $r = h(D / n)$ cited from
Ahlswede–Simonyi [1, Th. 4] in Section I are non-theorem prose context; all finite-length analytical
expressions evaluated in Section IV are formalized directly.

- `Papers/arxiv_2606_14203/Basic.lean`: binary words `Word n := Fin n → ZMod 2`, bitwise complement
  `bitNot`, word concatenation/splitting (`appendWord`, `splitLeft`, `splitRight`), circular shift
  and inverse (`circShift`, `circUnshift`), binary index bijection `wordIndexEquiv`, Hamming weight
  sphere count `card_hammingNorm_eq`, and finite tail-sum expectation identity `sum_tail_indicator`.
- `Papers/arxiv_2606_14203/OptimalAndDBI.lean`: uncoded baseline `dUnc` and proof
  `expectedDist_uncoded` ($D_{\mathrm{unc}}(k) = k / 2$), normalized bit-flip savings
  `bitFlipSaving`, sphere-packing threshold `dMax`, optimal transition-weight PMF `pOpt`, optimal
  expected bit-flip bound `dOpt` (Eqs. (1)–(5)), codebook existence `exists_optCodebook`,
  encoder/decoder round-trip `optDecode_optEncode`, information-theoretic optimality lower bound
  `dOpt_le_expectedDist_codebook`, Data Bus Inversion encoder/decoder (`dbiEncode`, `dbiDecode`),
  optimality at $b = 1$ (`dMax_one_eq_ceil_half`, `expectedDist_dbiEncode_eq_dDBI`), and exact
  special-point identities (`dOpt_zero`, `dOpt_maxRedundancy`, `dOpt_golay_point`).
- `Papers/arxiv_2606_14203/PartitionedInversion.lean`: balanced $b$-block partition sizes and
  coordinate equivalences (`piBlockLen`, `piWordEquiv`, `piEncodedEquiv`), Partitioned Inversion
  encoder/decoder (`piEncode`, `piDecode`, `piDecode_piEncode`), and exact expected bit-flip
  distance `expectedDist_piEncode_eq_dPI` matching Eq. (6) (`dPI`).
- `Papers/arxiv_2606_14203/RandomSchemes.lean`: Pure Random (PR) encoder/decoder (`prEncode`,
  `prDecode`, `prDecode_prEncode`), candidate binomial distance PMF `pr_candidate_dist_pmf`
  (Eq. (9)), exact expected distance `expectedDist_prEncode_eq_dPR` and
  `expectedDist_prEncode_avg_eq_dPR` matching Eq. (10) (`dPR`), i.i.d. uniform $(k + b)$-bit
  approximation `expectedDist_iidUniform_eq_dPRApprox` matching Eq. (11) (`dPRApprox`), Random &
  Inversion (RI) encoder/decoder (`riEncode`, `riDecode`, `riDecode_riEncode`), folded binomial
  effective-distance PMF `ri_effective_dist_pmf` (Eqs. (12)–(13)), and exact expected distance
  `expectedDist_riEncode_eq_dRI` and `expectedDist_riEncode_avg_eq_dRI` matching Eq. (14) (`dRI`).
- `Papers/arxiv_2606_14203/ShiftInversion.lean`: codebook-free Shift & Inversion (SI)
  encoder/decoder (`siEncode`, `siDecode`, `siDecode_siEncode`), circular-shift periodicity and
  power-of-two redundancy saturation (`circShift_mod_eq`, `si_distinct_shifts_saturate_pow_two`),
  analytical approximation `dSIApprox` (Eq. (15)), and elementary-operation encoding complexity
  formulas (`OpCostModel`, `complexityDBI`, `complexityPI`, `complexityPR`, `complexityRI`,
  `complexitySI`, `complexityOpt`) from Section III-E and Table I.
- `Papers/arxiv_2606_14203.lean`: root umbrella module exporting all five submodules.
