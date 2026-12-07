# Formalization of *Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra* (`arXiv:2609.04745`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the paper
*Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra* by **Thao Nhi Nguyen Huynh**
and **Viet Khanh Huynh** (`arXiv:2609.04745`, 2026-09-04; printed in the LaTeX source in
family-name-first order as *Nguyen Huynh Thao Nhi* and *Huynh Viet Khanh*).

All results in `Lie_ideals_of_Toeplitz_algebra.tex.tex`—all
definitions, lemmas, propositions, theorems, corollaries, inclusion relations, and the remark on
graded associative ideals—are proved strictly **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no extra axioms. Every declaration is placed inside
`namespace Papers.arxiv_2609_04745`.

## Source & Attribution

- **Title**: *Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra*
- **Author(s)**: Thao Nhi Nguyen Huynh, Viet Khanh Huynh
- **Copyright**: Copyright © 2026 Thao Nhi Nguyen Huynh, Viet Khanh Huynh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04745 (`arXiv:2609.04745v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conventions

- **Canonical carriers**: The Toeplitz algebra is realized as the Leavitt path algebra
  `TauCeti.leavittPathAlgebra K ToeplitzVertex` over the two-vertex quiver `E_T` (`v` regular
  with loop `e` and sink arrow `f` to `w`). The Laurent quotient lands in `LaurentPolynomial K`
  (`K[T;T⁻¹]`); the faithful shift representation lands in `Matrix.RcfMatrix ℕ K` and identifies
  the finitary ideal `F` with `Matrix.FinSuppMatrix ℕ K`; associative derivations use
  `TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)`; Lie ideals, quotients, and Lie derivations
  use Mathlib's `LieIdeal`, `LieSubmodule.Quotient`, `LieAlgebra.center`, and `LieDerivation`;
  and the `ℤ`-grading uses `TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex`.
- **0-based matrix and path indexing**: The source paper indexes natural numbers starting at `1`
  (`α₁ = w`, `α_i = e^{i-2}f` for `i ≥ 2`, `F_{ij} = α_i α_j^*`, with `F_{11} = w`). In Lean,
  `αPath K : ℕ → ToeplitzAlgebra K`, `FMat K : ℕ → ℕ → ToeplitzAlgebra K`, and `Matrix.RcfMatrix ℕ K`
  use `0`-based `ℕ` indices: `αPath K 0 = wIdem K`, `αPath K (k + 1) = eGen K ^ k * fGen K`, and
  `FMat K i j` corresponds to `F_{i+1,j+1}` (so `FMat K 0 0 = wIdem K`).
- **Base ring generality**: Structural results that hold over arbitrary commutative rings (such as
  the Cuntz–Krieger / Jacobson universal property, matrix units, path basis, Laurent quotient,
  derived ideal `[T_K, T_K] = F`, center `Z(T_K) = K1`, quotient bracket formulas, associative
  derivations, and homogeneous components) are stated over `[CommRing K]`; classification theorems
  that divide by nonzero scalars are stated over `[Field K]`, matching the paper.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

- [Papers/arxiv_2609_04745.lean](Papers/arxiv_2609_04745/) — Umbrella module re-exporting all seven
  formalization modules.
- [ToeplitzAlgebra.lean](Papers/arxiv_2609_04745/ToeplitzAlgebra.lean) — Toeplitz quiver `ToeplitzVertex`, Cuntz–Krieger
  and Jacobson generators (`vIdem`, `wIdem`, `eGen`, `eStar`, `fGen`, `fStar`, `XGen`, `YGen`),
  universal lifting `mkJacobsonAlgHom`, sink paths `αPath`, matrix units `FMat`, and finitary
  ideal `FIdeal K = I(w)`.
- [ToeplitzRepresentations.lean](Papers/arxiv_2609_04745/ToeplitzRepresentations.lean) — Laurent homomorphism
  `laurentHom`, faithful shift representation `shiftRep`, path basis `pathBasis` /
  `unitalPathBasis`, four-summand decomposition `isInternal_toeplitzSummand`, non-unital algebra
  isomorphism `FNonUnitalAlgEquiv`, and `quotientEquivLaurent`.
- [FinitaryLieIdeals.lean](Papers/arxiv_2609_04745/FinitaryLieIdeals.lean) — Trace `traceF`, trace-zero commutator
  subspace `sSubmodule`, `[T_K, T_K] = F`, Lie ideals of `F^-`, center `Z(T_K) = K1`, and
  `s ⊆ L` for every noncentral Lie ideal `L`.
- [AssocDerivations.lean](Papers/arxiv_2609_04745/AssocDerivations.lean) — Lifted Laurent elements `tildeElement`, outer
  derivations `partialDeriv` / `partialDerivLie`, centralizer of `F` in `M_{rcf}(K)`,
  classification of associative derivations of `T_K`, and Lie derivations of `F^-`.
- [LieIdealClassification.lean](Papers/arxiv_2609_04745/LieIdealClassification.lean) — Quotient `T_K / s`, commutator
  brackets `[z_m, z_n]`, alternating form `betaForm` and radical `radBeta`, Lie ideals of
  Heisenberg-type algebras, full classification of Lie ideals of `T_K^-` (characteristic `0` and
  `p > 0`), and lattice inclusion/incomparability laws.
- [GradedIdeals.lean](Papers/arxiv_2609_04745/GradedIdeals.lean) — Homogeneous components `T_n`, `F_n`, and `s_n`,
  classification of graded Lie ideals of `T_K^-`, and proof that the only graded two-sided
  associative ideals of `T_K` are `⊥`, `FIdeal K`, and `⊤`.
- [LieDerivations.lean](Papers/arxiv_2609_04745/LieDerivations.lean) — Central Lie derivations `centralLieDeriv`,
  direct-sum decomposition `lieDerivationEquiv` of all Lie derivations of `T_K^-`, and
  classification of degree-`d` homogeneous associative and Lie derivations.

## Source Correspondence

| Source Reference (`Lie_ideals_of_Toeplitz_algebra.tex.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2609_04745`) |
|:--- |:--- |:--- |
| Section 1, TikZ graph `E_T` (L66–76) & Section 2 | `ToeplitzAlgebra.lean` | `ToeplitzVertex`, `ToeplitzAlgebra`, `vIdem`, `wIdem`, `eGen`, `eStar`, `fGen`, `fStar`, `XGen`, `YGen`, `mkJacobsonAlgHom` |
| Section 3, `lem:matrix-units` (L136–138) | `ToeplitzAlgebra.lean`, `ToeplitzRepresentations.lean` | `FMat_mul_FMat`, `FIdeal`, `mem_FIdeal_iff_mem_FSubmodule`, `FBasis`, `FNonUnitalAlgEquiv` |
| Section 3, `lem:path-basis` (L146–155) | `ToeplitzRepresentations.lean` | `pathBasis`, `unitalPathBasis`, `isInternal_toeplitzSummand` |
| Section 3, `lem:quotient` (L163–165) | `ToeplitzRepresentations.lean` | `laurentHom`, `laurentHom_surjective`, `ker_laurentHom_eq_FIdeal`, `quotientEquivLaurent` |
| Section 4, `lem:s-trace-zero` (L168–176) | `FinitaryLieIdeals.lean` | `traceF`, `sSubmodule`, `FSubmodule_eq_span_FMat00_sup_s`, `isCompl_span_FBasis00_sInFSubmodule` |
| Section 4, `prop:derived` (L178–190) | `FinitaryLieIdeals.lean` | `commutatorSubmodule_toeplitz_eq_FSubmodule`, `derived_top_eq_FLieIdeal` |
| Section 4, `lem:s-ideal` (L194–206) | `FinitaryLieIdeals.lean` | `sLieIdeal`, `sLieIdealF` |
| Section 4, `lem:F-lie-ideals` (L211–239) | `FinitaryLieIdeals.lean` | `sLieIdealF_le_of_ne_bot`, `lieIdeal_F_eq_bot_or_s_or_top` |
| Section 4, `lem:center` (L241–264) | `FinitaryLieIdeals.lean` | `centerLieIdeal`, `center_toeplitz_eq`, `mem_center_toeplitz_iff`, `subalgebra_center_toeplitz_eq_bot` |
| Section 4, `prop:noncentral-contains-s` (L267–275) | `FinitaryLieIdeals.lean` | `sLieIdeal_le_of_not_le_center` |
| Section 4, `lem:bracket-quotient` (L278–368) | `LieIdealClassification.lean` | `cQuot`, `zQuot`, `laurentBar`, `isCompl_VSubmodule_cSubmodule`, `lie_cQuot_zQuot`, `lie_zQuot_zQuot` |
| Section 4, `rad(β)` & `lem:heisenberg-ideals` (L370–396) | `LieIdealClassification.lean` | `betaForm`, `radBeta`, `center_quotient_eq`, `heisenberg_lieIdeal_iff`, `heisenberg_submodule_iff_isLieIdeal` |
| Section 4, `thm:classification` (L399–426) | `LieIdealClassification.lean` | `PKSubmodule`, `LLieIdeal`, `JLieIdeal`, `classification_lieIdeals`, `isLieIdeal_iff_classification` |
| Section 4, `cor:char0` (L428–434) | `LieIdealClassification.lean` | `lieIdeals_not_containing_F_charZero`, `lieIdeals_containing_F_charZero`, `lambdaLieIdeal` |
| Section 4, `cor:charpos` (L436–442) | `LieIdealClassification.lean` | `lieIdeals_not_containing_F_charPos`, `lieIdeals_containing_F_charPos` |
| Section 4, inclusion relations (L445–494) | `LieIdealClassification.lean` | `LLieIdeal_le_LLieIdeal_iff`, `JLieIdeal_le_JLieIdeal_iff`, `LLieIdeal_le_JLieIdeal_iff`, `LLieIdeal_inf_FLieIdeal`, `LLieIdeal_sup_FLieIdeal`, `incomparable_FLieIdeal_LLieIdeal`, `interval_sLieIdeal_JLieIdeal_scalar_charZero` |
| Section 4, `cor:graded-lie-ideals` (L496–604) | `GradedIdeals.lean` | `FGrade`, `grade_pos_eq`, `grade_zero_eq`, `grade_neg_eq`, `isInternal_FGradeInF`, `isHomogeneous_sSubmodule`, `graded_lieIdeal_iff`, `graded_lieIdeal_charZero_iff`, `graded_lieIdeal_charPos_iff` |
| Section 4, graded associative ideals Remark (L606–608) | `GradedIdeals.lean` | `isHomogeneous_FIdeal`, `nonzero_twoSidedIdeal_ge_FIdeal`, `graded_twoSidedIdeal_eq_bot_or_FIdeal_or_top`, `graded_twoSidedIdeal_iff` |
| Section 5, `prop:assoc-derivations-toeplitz` (L626–657) | `AssocDerivations.lean` | `tildeElement`, `partialDeriv`, `partialDerivLie`, `derivationLieAlgebra_decomp`, `derivationLieAlgebra_decomp_unique` |
| Section 5, `lem:centralizer-F-rcf` (L659–669) | `AssocDerivations.lean` | `centralizer_F_rcf`, `centralizer_FSubmodule_rcf` |
| Section 5, `lem:finitary-lie-derivations` (L672–702) | `AssocDerivations.lean` | `finitary_lie_derivation_eq_ad` |
| Section 5, representation `Φ` & `thm:lie-derivations-toeplitz` (L704–813) | `ToeplitzRepresentations.lean`, `LieDerivations.lean` | `shiftRep`, `shiftRep_injective`, `centralLieDeriv`, `lieDerivation_decomp`, `lieDerivation_decomp_unique`, `isInternal_lieDerivSummand`, `lieDerivationEquiv` |
| Section 5, `cor:homogeneous-derivations` (L816–928) | `LieDerivations.lean` | `coeffFunctional`, `isHomogeneous_innerAssocDeriv`, `isHomogeneous_partialDeriv_T`, `isHomogeneous_centralLieDeriv_coeffFunctional`, `homogeneous_assocDeriv_iff`, `homogeneous_lieDeriv_iff` |
