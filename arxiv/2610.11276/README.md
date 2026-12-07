# Reciprocity for Projective and Injective Direct Summands

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2610.11276v1**, *Reciprocity for projective and injective direct summands*, by Shigeo Koshitani and Taro Sakurai.

## Source & Attribution

- **Title**: *Reciprocity for projective and injective direct summands*
- **Authors**: Shigeo Koshitani and Taro Sakurai
- **arXiv**: [arXiv:2610.11276v1](https://arxiv.org/abs/2610.11276v1) (`math.RT`, submitted 2026-10-08; MSC 2020: Primary `16G10`; Secondary `20C20`, `16D70`, `18G65`)
- **Source License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal text at [creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Attribution & Adaptation Notice**: Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, provided without warranties. This Lean 4 formalization is an adapted work translating and proving the mathematical definitions, lemmas, theorems, corollaries, and examples of `arXiv:2610.11276v1` in Lean 4 under the Apache-2.0 license. No endorsement by the original authors is implied.

## Overview

Robinson reciprocity classically relates multiplicities of projective covers in induced and restricted simple modules over modular group algebras, and was extended to finite-dimensional symmetric algebras by Koshitani. Koshitani and Sakurai generalize this reciprocity to arbitrary finite-dimensional algebras $A$ and $B$ over a field $F$ by introducing **skew $(A, B)$-bimodules** — $(A, B)$-bimodules $M$ for which $M \otimes_B B^*$ is projective as a left $A$-module and $A^* \otimes_A M$ is projective as a right $B$-module — and proving two main results:

1. **Theorem B (Stable–Costable Tensor–Hom Adjunction)**: For any skew $(A, B)$-bimodule $M$ over finite-dimensional $F$-algebras $A$ and $B$, the ordinary tensor–Hom isomorphism $\mathrm{Hom}_B(X \otimes_A M, Y) \simeq_F \mathrm{Hom}_A(X, \mathrm{Hom}_B(M, Y))$ restricts to a bijection between morphisms factoring through projective right $B$-modules and morphisms factoring through injective right $A$-modules, inducing a natural $F$-linear isomorphism
   $$\underline{\mathrm{Hom}}_B(X \otimes_A M, Y) \simeq_F \overline{\mathrm{Hom}}_A(X, \mathrm{Hom}_B(M, Y)).$$
2. **Theorem A (Reciprocity for Projective and Injective Direct Summands)**: Combining Theorem B with Krull–Schmidt decompositions into projective-free and projective parts ($\Omega^0(X) \oplus P$) and injective-free and injective parts ($\Sigma^0(Y) \oplus I$) yields the general-field multiplicity identity
   $$[P(T) \mid S \otimes_A M] \cdot \dim_F \mathrm{End}_B(T) = [I(S) \mid \mathrm{Hom}_B(M, T)] \cdot \dim_F \mathrm{End}_A(S)$$
   for simple right $A$- and $B$-modules $S$ and $T$, and hence over a splitting field
   $$[P(T) \mid S \otimes_A M] = [I(S) \mid \mathrm{Hom}_B(M, T)].$$
   Specializing to perfect bimodules over Frobenius algebras gives $[P(T) \mid S \otimes_A M] = [I(S) \mid T \otimes_B M^\vee]$ (Corollary 3.3), and over symmetric algebras recovers Koshitani's reciprocity $[P(T) \mid S \otimes_A M] = [P(S) \mid T \otimes_B M^*]$ (Corollary 3.4).

## Module Architecture

- `Papers/arxiv_2610_11276.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_2610_11276/Defs.lean`: Bimodule balanced tensor products (`RightTensor`, `LeftTensor`), bimodule Hom and duals (`RightHom`, `RightDual`, `StandardDual`), double-dual equivalences, ordinary tensor–Hom adjunction and naturality (`tensorHomEquiv`, `tensorHomEquiv_naturality`), `IsPerfectBimodule`, `IsSkewBimodule`, projective covers and injective hulls (`projectiveCover`, `injectiveHull`), and algebra classes (`IsSplitAlgebra`, `IsFrobeniusAlgebra`, `IsSymmetricAlgebra`).
- `Papers/arxiv_2610_11276/Preliminaries.lean`: Stable and costable Hom spaces (`projFactorSubmodule`, `StableHom`, `injFactorSubmodule`, `CostableHom`), Lemmas 2.1 and 2.2, Remark 2.3, projective-free and injective-free decompositions (`projFree`, `projPart`, `injFree`, `injPart`), and Lemmas 2.4 and 2.5.
- `Papers/arxiv_2610_11276/MainResults.lean`: Proof of Theorem B and its naturality, `StandardDual` submodule duality and injective-hull Hom-dimension multiplicity formula, Remark 3.2 (general-field reciprocity), Theorem A (split and algebraically closed formulations), Corollary 3.3 (Frobenius algebras), and Corollary 3.4 (symmetric algebras, including a self-contained trace-pairing proof of $I(S) \simeq P(S)$).
- `Papers/arxiv_2610_11276/OuterBimodule.lean`: External tensor-product $(A, B)$-bimodules $L \otimes_F R$, associativity and currying equivalences, the Section 1 example $A \otimes_F B$, direct sums of skew bimodules, and Example 4.1 ($M = P(U)^\vee \otimes_F P(V)$).
- `Papers/arxiv_2610_11276/Examples.lean`: Example 4.2 ($N = D^* \otimes_F E$, isomorphism classes $\mathrm{Irr}(A)$ via `SimpleIsoClass`, canonical semisimple modules $D$ and $E$, piecewise dichotomies for $S \otimes_A N$ and $\mathrm{Hom}_B(N, T)$, and zero multiplicities) together with the $3$-dimensional upper-triangular matrix algebra `UpperTri2 F` witnessing a non-Frobenius, non-symmetric split algebra over which $M \oplus N$ is skew, non-perfect, and has multiplicity $1$.

## Theorem Correspondence Ledger

| Source Item (`st-cat.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1: Standard duality $(-)^* = \mathrm{Hom}_F(-, F)$ | `StandardDual`, `StandardDual.bidualEquivRight`, `StandardDual.bidualEquivLeft` | `Defs.lean` |
| Section 1: Projective cover $P(X)$ and injective hull $I(X)$ | `projectiveCover`, `projectiveCoverπ`, `injectiveHull`, `injectiveHullι` | `Defs.lean` |
| Section 1: Perfect and skew $(A, B)$-bimodules | `IsPerfectBimodule`, `IsSkewBimodule` | `Defs.lean` |
| Section 1 (line 172): $A \otimes_F B$ is perfect and skew | `isPerfectBimodule_outerBimodule_self`, `isSkewBimodule_outerBimodule_self` | `OuterBimodule.lean` |
| **Theorem A** | `reciprocity_projective_injective`, `reciprocity_of_isProjectiveCover_isInjectiveEnvelope`, `reciprocity_of_isAlgClosed` | `MainResults.lean` |
| Section 1: Stable and costable Hom spaces $\underline{\mathrm{Hom}}_B$, $\overline{\mathrm{Hom}}_A$ | `projFactorSubmodule`, `StableHom`, `injFactorSubmodule`, `CostableHom` | `Preliminaries.lean` |
| **Theorem B** | `map_projFactorSubmodule_tensorHomEquiv`, `stableCostableTensorHomEquiv`, `stableCostableTensorHomEquiv_naturality` | `MainResults.lean` |
| **Lemma 2.1** | `projective_rightTensor_of_injective` | `Preliminaries.lean` |
| **Lemma 2.2** | `injective_rightHom_of_projective`, `rightHomSelfEquivDualLeftTensor` | `Preliminaries.lean` |
| **Remark 2.3** | `isSkewBimodule_iff_projective_and_injective` | `Preliminaries.lean` |
| Section 2.2: $\Omega^0(X)$ and $\Sigma^0(Y)$ decompositions | `projFree`, `projPart`, `projFreeProdEquiv`, `IsInjectiveFree`, `injFree`, `injPart`, `injFreeProdEquiv` | `Preliminaries.lean` |
| **Lemma 2.4** | `stableHomEquivProjFreeHom` | `Preliminaries.lean` |
| **Lemma 2.5** | `costableHomEquivInjFreeHom` | `Preliminaries.lean` |
| Section 3: $\dim_F \mathrm{Hom}_A(S, J) = [I(S) \mid J] \cdot \dim_F \mathrm{End}_A(S)$ | `finrank_linearMap_eq_multiplicity_injectiveHull_mul_finrank_end`, `indecomposableMultiplicity_standardDual` | `MainResults.lean` |
| **Remark 3.2** (lines 510–517): General-field reciprocity | `reciprocity_mul_finrank_end` | `MainResults.lean` |
| **Corollary 3.3** | `isSkewBimodule_of_isPerfectBimodule`, `rightTensorRightDualEquiv`, `reciprocity_frobenius` | `MainResults.lean` |
| **Corollary 3.4** | `rightDualEquivStandardDual`, `nonempty_injectiveHull_linearEquiv_projectiveCover`, `reciprocity_symmetric` | `MainResults.lean` |
| **Example 4.1** (lines 551–585): $M = P(U)^\vee \otimes_F P(V)$ | `example41Bimodule`, `isSkewBimodule_example41Bimodule`, `example41RightTensorEquiv`, `reciprocity_example41Bimodule` | `OuterBimodule.lean` |
| **Example 4.2** (lines 588–639): $N = D^* \otimes_F E$ | `example42Bimodule`, `example42CanonicalD`, `example42CanonicalE`, `example42CanonicalBimodule`, `isSkewBimodule_example42CanonicalBimodule`, `example42Canonical_rightTensor_dichotomy`, `example42Canonical_rightHom_dichotomy`, `reciprocity_example42CanonicalBimodule` | `Examples.lean` |
| Section 4 (lines 587, 641): Non-symmetric split witness & $M \oplus N$ | `isSkewBimodule_prod`, `UpperTri2`, `not_isFrobeniusAlgebra_upperTri2`, `not_isSymmetricAlgebra_upperTri2`, `exists_skew_not_perfect_nonzero_multiplicity` | `OuterBimodule.lean`, `Examples.lean` |
