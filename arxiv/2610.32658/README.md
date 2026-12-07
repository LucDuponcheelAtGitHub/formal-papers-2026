# Quantitative Lower Bounds on the van den Berg–Kesten Gap (`arXiv:2610.32658v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2610_32658`) of Pierre Tesio's preprint
*"How much do increasing events occur disjointly?"* (`arXiv:2610.32658v1`).

## Source & Attribution

- **Title**: *How much do increasing events occur disjointly?*
- **Author(s)**: Pierre Tesio
- **Copyright**: Copyright © 2026 Pierre Tesio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32658 (`arXiv:2610.32658v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None. All compiled mathematical definitions, intermediate propositions and lemmas, main lower
bounds, and threshold sharpness and global-obstruction results in `arXiv:2610.32658v1`
(`abkt.tex`) are mathematically consistent and formalize faithfully
under standard Lean axioms.

The formalization builds directly on the shared Boolean-cube percolation and Bernoulli
subgaussian foundations from `PaperLib`:

- `PaperLib.Probability.Percolation.BernoulliProduct` (`bernoulliHomMeasure`,
  `bernoulliProdMeasure`, `setCoord`, `splitSetMeasurableEquiv`,
  `iIndepFun_eval_bernoulliProdMeasure`)
- `PaperLib.Probability.Percolation.DisjointOccurrence` (`IsCylinderWitness`,
  `disjointOccur`, `openCoords`, `indicatorConfig`)
- `PaperLib.Probability.Percolation.PivotalRusso` (`pivotalSet`, `sensitiveSet`,
  `coordInfluence`)
- `PaperLib.Probability.Concentration.KearnsSaul` (`kearnsSaulConst`,
  `hasSubgaussianMGF_sub_bernoulliMeasure`, `tendsto_kearnsSaulRatio_nhdsGT_zero`)

## Module Map

| Module | Source Section | Core Results |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1 & 3 | `bkGap`, `disjointTestimony`, `defectEvent`, `productGap`, `coordInf`, `totalInfProduct`, `symmDisjointPivot`, `symmDisjointPivotProb`, `rhoL2Norm`, `rademacherBias`, `diagChar`, `talagrandPhi`, `talagrandPersp`, `kkHyperconst` ($B(p) \ge 1$), `thresholdEvent` |
| `StrengthenedBK.lean` | Section 1 | Strengthened BK inequality (`bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony`) and gap comparison (`productGap_le_bkGap`, `bkGap_eq_productGap_add`) |
| `PhiCalculus.lean` | Section 4.1 & Appendix | All five parts of the `talagrandPhi` / `talagrandPersp` convexity, monotonicity, and derivative-increment bounds |
| `SectionIdentities.lean` | Sections 2, 3 & 5 | Sections of `disjointTestimony` (`prodLastSection_disjointTestimony_*`), `symmDisjointPivotProb_last_eq`, exact 6-term identity (`productGap_exact_section_identity`), `totalInfProduct_exact_section_identity`, coordinate-relabeling invariance |
| `FourierIdentities.lean` | Sections 2 & 3 | Orthonormality, mutual independence, and Bessel bounds for `rademacherBias` and `diagChar`; pivotality/harmonic identities; diagonal Fourier identity (`setIntegral_defectEvent_diagChar`) and Bessel bound (`pq_mul_rhoL2Norm_le`) |
| `BiasedDecoupledEstimate.lean` | Section 4.1 & Appendix | Degree-one biased linear tail bound (`biased_linear_tail`), biased rare-pivotality estimate (`biased_rare_talagrand`), decoupled harmonic estimate (`rare_biased_decoupled`), and coordinate selection (`exists_coord_harmonic_error_le`) |
| `FirstLevelDiagonal.lean` | Section 4.2 | First-level diagonal Fourier estimate (`first_level_diagChar_bound`) and inversion lemma (`first_level_inversion`) |
| `MainTheorems.lean` | Sections 1 & 5 | Influence lower bound (`bkGap_influence_bound`, `bkGap_influence_bound_half`), symmetric disjoint pivot lower bound (`bkGap_sdp_bound`, `productGap_sdp_bound`), concrete `thresholdEvent 3 1` positivity witnesses, and asymptotic OR/Majority linkages |
| `ThresholdCombinatorics.lean` | Sections 1 & 6 | Symmetric threshold characterizations (`mem_disjointTestimony_thresholdEvent`, `mem_symmDisjointPivot_thresholdEvent`, `mem_sensitiveSet_thresholdEvent`), OR threshold $H_{n,1}$ asymptotics and exponent-$1/2$ optimality (`or_sdp_bound_asymp`, `or_influence_bound_asymp`, `or_sdp_exponent_half_optimal`), and Majority threshold $H_{2m+1,m+1}$ asymptotics |
| `GlobalObstruction.lean` | Section 6 | Threshold global obstruction $H_{n,\lfloor\alpha n\rfloor}$ for $3/8 < \alpha < 1/2$ (`global_obstruction_productGap_tendsto`, `global_obstruction_influence_exp_decay`, `global_obstruction_pi_exp_decay`, `global_obstruction_rho_exp_decay`) |
