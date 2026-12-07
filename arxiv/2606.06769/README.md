# Sequential Testing of Conditionally Constrained Hypotheses (`arXiv:2606.06769v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Eugenio Clerico, *"Sequential testing of conditionally constrained
hypotheses"* (`arXiv:2606.06769v2`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero
megatheorems.

## Source & Attribution

- **Title**: *Sequential testing of conditionally constrained hypotheses*
- **Author(s)**: Eugenio Clerico
- **Copyright**: Copyright © 2026 Eugenio Clerico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06769 (`arXiv:2606.06769v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Unconditional verification under standard Lean axioms**: Every compiled definition, lemma,
  proposition, theorem, corollary, and worked example in `main.tex`
  (`arXiv:2606.06769v2`) is formally proved under `propext`, `Classical.choice`, and `Quot.sound`.
  In particular, the external convex separation and minimal-face theorems (Rockafellar, Theorems
  11.3 and 18.1), the cited Borel hyperplane selection theorem (Clerico 2026, Corollary 3,
  `lemma:gem`), and the Arsenin–Kunugui Borel uniformization theorem (Kechris 1995, Theorem 18.18,
  used in `lem:mcc`) are proved unconditionally in `PaperLib.Analysis.Convex.ProperSeparation`,
  `PaperLib.MeasureTheory.Semianalytic.HyperplaneSelection`, and
  `PaperLib.SetTheory.Descriptive.ArseninKunugui.Corollaries`, respectively.
- **Indexing convention**: Infinite observation sequences are modeled on `ℕ → X` with 0-indexed
  filtration `seqFiltration X 0 = ⊥` (trivial initial history `Fin 0 → X`) and
  `seqFiltration X (n + 1) = Filtration.piLE n` (`σ(X_0, …, X_n)`), so step `t` corresponds to the
  paper's round `t + 1` conditioned on `X^t`.
- **Extended nonnegative arithmetic**: Processes take values in `ℝ≥0∞`, and affine product
  processes `seqAffineProcess` multiply factors using `mulTop a b := if a = ⊤ ∨ b = ⊤ then ⊤ else a * b`
  to match the paper's `0 · ∞ = ∞` pathwise product convention while keeping Lebesgue integrals
  (`∫⁻`) under the standard `0 · ∞ = 0` convention.
- **Empty `S` generality**: The single-step and sequential complete-class characterizations
  (`isSingleEVar_iff_exists_singleAffineEVar` and `isSeqEProcess_iff_exists_seqAffineEProcess`) hold
  even without assuming `S.Nonempty`, since `S = ∅` makes `singleHyp Phi S = ∅` and
  `effDomain Phi S = ∅`, so `e_0 ≡ ⊤` trivially majorizes every e-variable and e-process.

## Module Map

### `Papers/arxiv_2606_06769/`

- `Papers/arxiv_2606_06769.lean`: Root export module re-exporting all 17 submodules.
- `Papers/arxiv_2606_06769/Defs.lean`: Path projections/concatenations, natural filtrations
  (`seqFiltration`, `finFiltration`), nonnegative processes (`IsNonnegProcess`), bounded stopping
  times (`IsBoundedStoppingTime`), stopped evaluation (`evalProcessAt`), shifted continuation
  processes (`shiftProcess`), single-step/conditional hypotheses (`singleHyp`, `condHyp`,
  `finCondHyp`), e-variables and e-processes (`IsSingleEVar`, `IsSeqEProcess`), effective domain
  `effDomain`, support function `supportFun`, affine parameter set `affineParamSet`, single-step
  affine e-variables `singleAffineEVar` / `singleAffineEVarClass`, `mulTop` (`0 · ∞ = ∞`),
  predictable parameter sequences `IsSeqAffineParam`, affine product processes `seqAffineProcess` /
  `seqAffineEProcessClass`, and level-`T` domination `DominatesAtLevel`.
- `Papers/arxiv_2606_06769/EffectiveDomain.lean`: Achievable mean convex hull
  (`lemma:convexhull`), minimal face characterization `𝒳_{Φ, S} = Φ⁻¹(aff F)` (`lemma:exF`),
  Borel measurability and full measure of `𝒳_{Φ, S}` (`lemma:XP`), relatively open core
  `ropenCore` and its invariance lemmas (`lemma:ropen`), and validity of affine e-variables and
  predictable affine product e-processes (`lemma:EePevar`, `lemma:EePinfeproc`).
- `Papers/arxiv_2606_06769/OneStepDomination.lean`: One-step product measure gluing
  (`prodSingleCond`), shifted expectation bounds, and the one-step domination theorem (`lemma:dom`).
- `Papers/arxiv_2606_06769/CoarsenedTrees.lean`: Branching degree `coarseDim`, finite `d`-ary tree
  geometry and path traces, parameter space `finTreeParamSet` (`Θ_T`), discrete coarsened tree
  measures `finTreeMeasure` (`Q_θ`), `finCoarseHyp` (`bar ℋ_{Φ, S}^T`), and cylinder weight formula
  (`eq:pi`).
- `Papers/arxiv_2606_06769/CoarsenedMeasures.lean`: Infinite `d`-ary tree parameters `InfTreeParam`,
  Ionescu–Tulcea coarsened measures `seqCoarseMeasure` and `seqCoarseHyp` (`bar ℋ_{Φ, S}^∞`),
  coarsened inclusions (`lemma:coarse`), and Borel / standard Borel structure of `Θ_T`
  (`lemma:ThBor`).
- `Papers/arxiv_2606_06769/CoarsenedSuprema.lean`: Nonemptiness of `Θ_T` and finite-horizon
  equivalence of suprema (`lemma:supsup`).
- `Papers/arxiv_2606_06769/StoppedSuprema.lean`: Infinite-horizon lifted stopped-process supremum
  equivalence (`cor:supsup`) and finite-tree stopped evaluation equivalence.
- `Papers/arxiv_2606_06769/MasksSemianalytic.lean`: Finite-tree stopping masks `FinTreeMask`,
  induced masks `inducedMask`, surjectivity of `(τ, θ) ↦ (M_{τ, θ}, θ)` (`lemma:surj`), mask
  evaluation identity, and upper semi-analyticity of the continuation envelope
  (`prop:continuation-envelope-usa`).
- `Papers/arxiv_2606_06769/InductiveDomination.lean`: Continuation-envelope normalization,
  Borel hyperplane selection inductive step `exists_step_dominatesAtLevel_succ`, and global
  predictable affine domination on `𝒳_{Φ, S} = X` for Borel `S`.
- `Papers/arxiv_2606_06769/MainTheorem.lean`: Subspace reduction to `effDomain Phi S` and
  `ropenCore Phi S`, sequential complete-class theorem `isSeqEProcess_iff_exists_seqAffineEProcess`
  (`thm:eprocess_maj`), single-step complete-class theorem
  `isSingleEVar_iff_exists_singleAffineEVar` (`prop:evar`), and concrete bounded-mean
  non-vacuity and non-affinity witness `boundedMean_completeClass_witness`.
- `Papers/arxiv_2606_06769/MinimalCompleteDefs.lean`: Definitions of maximal e-variables and
  e-processes (`IsMaximalSingleEVar`, `IsMaximalSeqEProcess`), complete and minimal complete classes
  (`IsCompleteEVarClass`, `IsMinimalCompleteEVarClass`, `IsCompleteEProcClass`,
  `IsMinimalCompleteEProcClass`), `maxAffineParamSet` (`Λ_{Φ, S}^⋆`),
  `maxSingleAffineEVarClass` (`ℰ_{Λ_{Φ, S}^⋆}`), `IsMaxSeqAffineParam`, and
  `maxSeqAffineEProcessClass` (`ℰ_{Λ_{Φ, S}^⋆}^∞`).
- `Papers/arxiv_2606_06769/MinimalCompleteClass.lean`: Closedness/Borel measurability of
  `Λ_{Φ, S}`, Borel measurability of `Λ_{Φ, S}^⋆` and Borel maximal selector `J` (`lem:mcc`),
  minimal completeness of `ℰ_{Λ_{Φ, S}^⋆}` and `ℰ_{Λ_{Φ, S}^⋆}^∞` (`prop:mcc`), and singleton
  equality-constraint collapse (`cor:mcc`).
- `Papers/arxiv_2606_06769/SymmetricMatrixHelpers.lean`: Isometric upper-triangular trace packing
  `symPack` / `symUnpack` onto `Fin (symDim d) → ℝ` (`symPack_dotProduct_symPack`) and symmetric
  spectral / PSD helpers for Section 6 and Appendix A.
- `Papers/arxiv_2606_06769/BoundedMedianExamples.lean`: Section 6 examples for the bounded
  multivariate mean (`B^d`, `S = ε B^d`, `Λ^⋆ = Λ`) and conditional median (`Φ(x) = (1_{x<q}, 1_{x>q})`,
  `S = (-∞, 1/2]^2`, strict one-sided inclusion `Λ^⋆ ⊂ Λ`).
- `Papers/arxiv_2606_06769/CovarianceBoundExample.lean`: Section 6 example for zero mean under a
  covariance bound (`X = ℝ^d`, `Φ(x) = (x, x x^⊤)`, `S = {0} × {M ⪰ 0 : M ⪯ I_d}`, block-PSD
  characterization of `Λ_{Φ, S}`, and `Λ^⋆ = Λ`).
- `Papers/arxiv_2606_06769/AxialSphereBase.lean`,
  `Papers/arxiv_2606_06769/AxialSphereExample.lean`: Section 6 and Appendix A (`app:axial`) example
  for axial concentration on `𝕊² ⊂ ℝ³` (`Φ(x) = x x^⊤`, `S = {M ⪰ 0 : Tr(M) = 1, M ⪯ ρ I_3}`),
  covering empty/trivial regimes `ρ < 1/3` and `ρ ≥ 1`, trace-shift invariance `e_{A + ξ I_3} = e_A`,
  rank-one collapse `Λ^⋆ ⊂ Λ` for `1/2 ≤ ρ < 1`, and rank-two full maximality `Λ^⋆ = Λ` for
  `1/3 ≤ ρ < 1/2`.

### Shared Prerequisites in `PaperLib/`

- `PaperLib/Analysis/Convex/ProperSeparation.lean`: Proper hyperplane separation
  (`Convex.exists_pi_dotProduct_properlySep`, Rockafellar Theorem 11.3), `EReal` linear supremum
  equality over `intrinsicInterior`, downward-closed Carathéodory
  (`Convex.mem_convexHull_fin_of_downwardClosed`, `lemma:caradown`), and minimal convex faces
  (`Set.exists_isConvexFace_minimal_of_inter_nonempty`, Rockafellar Theorem 18.1, `lemma:face`).
- `PaperLib/Analysis/Convex/Straszewicz.lean`: Convex-face primitives `Set.IsConvexFace` and
  exposed/relative-interior convex lemmas.
- `PaperLib/MeasureTheory/Semianalytic/Basic.lean`: `UpperSemianalytic` / `LowerSemianalytic`
  definitions and closure properties under suprema and measurable composition.
- `PaperLib/MeasureTheory/Semianalytic/HyperplaneSelection.lean`: Unconditional proof of
  Clerico's Borel hyperplane selection theorem
  (`MeasureTheory.exists_measurable_dotProduct_hyperplane_selection`, `lemma:gem`), sup-norm ball
  domination duality, and sharpness witnesses.
- `PaperLib/SetTheory/Descriptive/ArseninKunugui/Corollaries.lean`: Arsenin–Kunugui Borel
  projection and selector theorems (`measurableSet_fst_image_of_isSigmaCompact_sections`,
  `exists_global_borel_selector_of_isSigmaCompact_sections`, Kechris 1995, Theorem 18.18).

## Source Correspondence

| Source reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 (`Setting`) | `seqFiltration`, `IsNonnegProcess`, `IsBoundedStoppingTime`, `evalProcessAt`, `singleHyp`, `condHyp`, `finCondHyp`, `IsSingleEVar`, `IsSeqEProcess` |
| Section 3 | `Papers.arxiv_2606_06769.measurableSet_effDomain`, `measure_effDomain_eq_one` |
| Section 3 | `Papers.arxiv_2606_06769.isSingleEVar_singleAffineEVar` |
| Section 3 | `Papers.arxiv_2606_06769.isSingleEVar_iff_exists_singleAffineEVar` |
| Section 3 (`\label{fig:proof}` proof sketch) | `Papers.arxiv_2606_06769.boundedMean_completeClass_witness` |
| Section 4 | `Papers.arxiv_2606_06769.isSeqEProcess_seqAffineProcess` |
| Section 4 | `Papers.arxiv_2606_06769.isSeqEProcess_iff_exists_seqAffineEProcess`, `exists_seqAffineParam_dominates_of_effDomain_eq_univ` |
| Section 4 | `Papers.arxiv_2606_06769.exists_affineParam_dominates_one` |
| Section 4 | `MeasureTheory.exists_measurable_dotProduct_hyperplane_selection` |
| Section 5 | `IsMaximalSingleEVar`, `IsMaximalSeqEProcess`, `IsCompleteEVarClass`, `IsMinimalCompleteEVarClass`, `IsCompleteEProcClass`, `IsMinimalCompleteEProcClass`, `maxAffineParamSet`, `maxSingleAffineEVarClass`, `IsMaxSeqAffineParam`, `maxSeqAffineEProcessClass` |
| Section 5, App. E | `Papers.arxiv_2606_06769.measurableSet_maxAffineParamSet`, `exists_borel_selector_maxAffineParamSet`, `exists_borel_selector_maxAffineParamSet_subtype` |
| Section 5 | `Papers.arxiv_2606_06769.isMinimalCompleteEVarClass_maxSingleAffineEVarClass`, `isMinimalCompleteEProcClass_maxSeqAffineEProcessClass`, `mem_maxSingleAffineEVarClass_iff_isMaximal`, `mem_maxSeqAffineEProcessClass_iff_isMaximal` |
| Section 5 | `Papers.arxiv_2606_06769.maxAffineParamSet_eq_affineParamSet_of_singleton`, `isMinimalCompleteEVarClass_singleAffineEVarClass_of_singleton`, `isMinimalCompleteEProcClass_seqAffineEProcessClass_of_singleton` |
| Section 6 (`Bounded multivariate mean`) | `boundedBall_effDomain_eq_univ`, `boundedBall_supportFun`, `boundedBall_mem_affineParamSet_iff`, `boundedBall_singleAffineEVar`, `boundedBall_maxAffineParamSet_eq`, `boundedBall_isMinimalCompleteEVarClass`, `boundedBall_isMinimalCompleteEProcClass` |
| Section 6 (`Median`) | `median_effDomain_eq_univ`, `median_supportFun`, `median_mem_affineParamSet_iff`, `median_singleAffineEVar`, `median_mem_maxAffineParamSet_iff`, `median_maxAffineParamSet_ssubset`, `median_maxSingleAffineEVarClass_ssubset`, `median_maxSeqAffineEProcessClass_ssubset`, `median_isMinimalCompleteEVarClass`, `median_isMinimalCompleteEProcClass` |
| Section 6 (`Zero-mean under a covariance bound`) | `covPhi`, `covConstraintSet`, `cov_effDomain_eq_univ`, `cov_supportFun`, `cov_mem_affineParamSet_iff`, `cov_singleAffineEVar`, `cov_maxAffineParamSet_eq`, `cov_isMinimalCompleteEVarClass`, `cov_isMinimalCompleteEProcClass` |
| Section 6, App. A | `Sphere2`, `axialPhi`, `axialConstraintSet`, `axial_mem_singleHyp_iff`, `axial_effDomain_eq_univ`, `axial_singleAffineEVar_add_smul_one`, `axial_supportFun_ge_half`, `axial_mem_affineParamSet_iff_ge_half`, `axial_mem_maxAffineParamSet_iff_ge_half`, `axial_maxSingleAffineEVarClass_ssubset_ge_half`, `axial_maxSingleAffineEVarClass_eq_ge_half`, `axial_supportFun_lt_half`, `axial_mem_affineParamSet_iff_lt_half`, `axial_maxAffineParamSet_eq_lt_half`, `axial_maxSingleAffineEVarClass_eq_lt_half`, `axial_isMinimalCompleteEVarClass_rankOne_ge_half`, `axial_isMinimalCompleteEVarClass_rankTwo_lt_half`, `axial_isMinimalCompleteEProcClass_seqAffine_lt_half` |
| Appendix B.1 | `Convex.exists_pi_dotProduct_properlySep` |
| Appendix B.2 | `Papers.arxiv_2606_06769.mem_convexHull_range_iff_exists_singleHyp_univ` |
| Appendix B.2 | `Set.exists_isConvexFace_minimal_of_inter_nonempty` |
| Appendix B.2 | `Convex.mem_convexHull_fin_of_downwardClosed` |
| Appendix C.1 | `Papers.arxiv_2606_06769.exists_face_effDomain_eq`, `effDomain_eq_univ_imp_inter_intrinsicInterior_nonempty` |
| Appendix C.2 | `Papers.arxiv_2606_06769.ropenCore_nonempty`, `effDomain_ropenCore`, `supportFun_ropenCore`, `affineParamSet_ropenCore` |
| Appendix F.1 | `Papers.arxiv_2606_06769.finCoarseHyp_subset_finCondHyp`, `seqCoarseHyp_subset_condHyp` |
| Appendix F.1 | `Papers.arxiv_2606_06769.measurableSet_finTreeParamSet`, `standardBorelSpace_finTreeParamSet` |
| Appendix F.2 | `Papers.arxiv_2606_06769.iSup_finCondHyp_lintegral_eq_finCoarseHyp` |
| Appendix F.2 | `Papers.arxiv_2606_06769.cor_supsup_shift`, `iSup_condHyp_evalProcessAt_eq_finCoarse` |
| Appendix F.3 | `Papers.arxiv_2606_06769.inducedMask_surjective` |
| Appendix F.4 | `Papers.arxiv_2606_06769.upperSemianalytic_continuationEnvelope` |

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, corollaries, and worked examples in
Eugenio Clerico, *"Sequential testing of conditionally constrained hypotheses"*
(`main.tex`, `arXiv:2606.06769v2`) were formalized faithfully and
verified under standard Lean axioms without statement modifications or counterexamples.
