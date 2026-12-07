# Formalization of `arXiv:2609.14285`: Characterizing (Co)Free Dagger Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characterizing (Co)Free Dagger Categories*
- **Author(s)**: Jean-Simon Pacaud Lemay
- **Copyright**: Copyright © 2026 Jean-Simon Pacaud Lemay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14285 (`arXiv:2609.14285v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, module system) formalization of every definition, construction, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2609.14285v1`, 2026-09-13). All proofs are self-contained over `Mathlib` and the reusable `CategoryTheory.Dagger` and `Semigroup` library modules below, using **strictly standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero conjectures.

Sections 2, 3, 4.1, and 4.2—including all cofree characterizations (`IsCofree D ↔ Nonempty (RectangularBanded D) ↔ IsCAlgebra D`), `RBDAG ≅ C-ALG`, non-faithfulness, non-fullness, and non-monadicity of `Cat.cofreeDagger.{v, u}`, and `IsFree D ↔ Nonempty (ZigzagStructure D)`—are formalized across arbitrary universes `(v, u)` (`Cat.{v, u}`, `DaggerCat.{v, u}`). Section 4.3 (`ZCoalgDaggerCat.{u}`, `ZZDAG.{u, u} ≅ Z-COALG.{u} ≃ CAT.{u, u}`, and `comonadicLeftAdjoint_freeDagger.{u}`) holds for `Cat.{u, u}` (`v = u`), matching the hom-universe constraint `max u v = v` required for `Cat.freeDagger` to yield an endoadjunction and comonad `DaggerCat.freeComonad.{u}` on `DaggerCat.{u, u}`.

Four minor localized discrepancies in `main.tex` (Green's $\mathcal{L}_\ast$ vs $\mathcal{R}_\ast$ in Eq. (17), the literal formula `((f, g), (h, k)) ↦ (f, k)` in Corollary 3.27, fullness/monadicity wording in the Section 3.3 closing remark, and entrywise preservation of zigzag decompositions in the proof of the Section 4.3 zigzag-to-coalgebra functor lemma) are explicitly refuted on canonical carriers and paired with sharp repairs in [`Errata.lean`](Papers/arxiv_2609_14285/Errata.lean) and [Formalization Notes](#formalization-notes). Every main characterization theorem, strict category isomorphism, non-monadicity proof (for arbitrary `(v, u)`), and comonadicity theorem (for `Cat.{u, u}`) holds unconditionally and is proved in full.

---

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2609_14285`)

- **Top-level umbrella**: [`Papers/arxiv_2609_14285.lean`](Papers/arxiv_2609_14285/) (re-exports all 11 modules below).
- [`Defs.lean`](Papers/arxiv_2609_14285/Defs.lean): Universe-polymorphic universal properties (`IsCofreeOverAt`, `IsCofreeOver`, `IsCofree`, `IsFreeOverAt`, `IsFreeOver`, `IsFree`), universe-transfer lemmas, canonical strict dagger isomorphisms (`strictDaggerIsoOfIsCofreeOver`, `strictDaggerIsoOfIsFreeOver`), and unique lifts (`cofreeLift`, `freeExtend`).
- [`CofreeDefs.lean`](Papers/arxiv_2609_14285/CofreeDefs.lean): Characterization of Green's $\mathcal{R}$-relation on rectangular bands (`greenR_iff_of_isRectangularBand`), rectangular banded dagger categories (`RectangularBanded`, `RectangularBanded.op`), band quotients (`BandQuot`, `BandQuot.proj`), `RBDAG` (`RBDaggerCat`), `C`-algebras (`CAlgDaggerCat`, `IsCAlgebraStr`, `IsCAlgebra`), canonical rectangular band on `CofreeDagger B`, and a concrete non-commutative witness over `SingleObj (Multiplicative ℤ)`.
- [`FreeDefs.lean`](Papers/arxiv_2609_14285/FreeDefs.lean): Alternating zigzag paths (`AltZigzag`), zigzag dagger category structures (`ZigzagStructure`, `ZigCat`, `inclZig`), `ZZDAG` (`ZZDaggerCat`), `Z`-coalgebras (`ZCoalgDaggerCat`, `IsZCoalgStr`, `IsZCoalg`), canonical zigzag structure on `ZigzagDagger B`, and a true-zig witness over `SingleObj (Multiplicative ℤ)`.
- [`Section2.lean`](Papers/arxiv_2609_14285/Section2.lean): Section 2 (`isDagger_inv_of_strictCatIso`, `strictDaggerIsoOfStrictCatIso`) and Section 3 intro + Section 3.1 (cofree uniqueness, base changes via `StrictCatIso`/`op`/`ImageCategory`, canonical `CofreeDagger` universal property, object bijections, and hom-set identification of `ImageCategory (CofreeDagger.proj B)`).
- [`Section3RectangularBand.lean`](Papers/arxiv_2609_14285/Section3RectangularBand.lean): Section 3.2 (cofreeness of `BandQuot.proj D`, strict dagger isomorphism transport, induced rectangular band on any cofree dagger category, `IsCofree D ↔ Nonempty (RectangularBanded D)`, round-trip recovery, `BandQuot D ≅ E.ImageCategory`, and coincidence of all three induced band structures).
- [`Section3CAlgebras.lean`](Papers/arxiv_2609_14285/Section3CAlgebras.lean): Section 3.3 (uniqueness of `cofreeMonad` operations, equational characterization of `C`-algebras, bijection `RectangularBanded D ≃ IsCAlgebraStr`, three-way equivalence `isCofree_tfae`, strict categorical isomorphism `RBDAG ≅ C-ALG ≌ cofreeMonad.Algebra`, essential surjectivity of `cofreeComparison`, and proof that `Cat.cofreeDagger` is not monadic).
- [`Section4FreeZigzag.lean`](Papers/arxiv_2609_14285/Section4FreeZigzag.lean): Section 4 intro + Section 4.1 (free uniqueness, base changes via `StrictCatIso`/`op`, canonical `ZigzagDagger` universal property, object bijections, uniqueness/minimality of zigzag normal forms, faithfulness of `N`, and `B ≅ N.ImageCategory`).
- [`Section4ZigzagDecomp.lean`](Papers/arxiv_2609_14285/Section4ZigzagDecomp.lean): Section 4.2 (calculus of zigs/zags/true zigs/true zags, dual `ZigzagStructure.zag`, freeness over `ZigCat D`, explicit extension formula `freeExtend_inclZig_map`, induced zigzag structure on any free dagger category, `IsFree D ↔ Nonempty (ZigzagStructure D)`, and inverse characterizations).
- [`Section4ZCoalgebras.lean`](Papers/arxiv_2609_14285/Section4ZCoalgebras.lean): Section 4.3 (unpacking `Z`-coalgebra normal forms, bijection `ZigzagStructure D ≃ IsZCoalgStr`, three-way equivalence `isFree_tfae`, functoriality without entrywise decomposition preservation via `inclZig`, strict isomorphism `ZZDAG ≅ Z-COALG`, equivalence `Z-COALG ≃ CAT`, and `ComonadicLeftAdjoint Cat.freeDagger`).
- [`Witnesses.lean`](Papers/arxiv_2609_14285/Witnesses.lean): Clifford rectangular-band decomposition of hom-sets (`homBandDecomp`), adjoint reversal of zigzag decompositions (`decomp_dagger_eq`), non-equivalence of `BandQuot`/`ImageCategory` on `CofreeDagger (Fin 2)` with `Fin 2`, non-faithfulness of `CofreeDagger.proj`, distinct `C`-algebra structures on `CofreeDagger (SingleObj (Multiplicative ℤ))`, joint witnesses on `CofreeDagger` and `ZigzagDagger`, and a nontrivial category that is neither cofree nor free.
- [`Errata.lean`](Papers/arxiv_2609_14285/Errata.lean): Counterexamples on genuine carriers and sharp repairs for Errata 1–4.

### Supporting Shared Library Modules (`PaperLib/`)

- [`PaperLib/CategoryTheory/Dagger/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/Basic.lean): `DaggerCategory`, `Functor.IsDagger`, `DaggerFunctor`, `Opposite.instDaggerCategory`.
- [`PaperLib/CategoryTheory/Dagger/StrictIso.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/StrictIso.lean): `StrictCatIso`, `StrictDaggerIso`, `Functor.ImageCategory`, `Functor.imageFactor`, `Functor.imageIncl`, `Functor.daggerToOp`, `Functor.daggerFromOp`, `DaggerCategory.ofStarMonoid`.
- [`PaperLib/CategoryTheory/Dagger/DaggerCat.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/DaggerCat.lean): `DaggerCat`, `DaggerCat.forgetToCat`, strict categorical/dagger isomorphism bridges.
- [`PaperLib/CategoryTheory/Dagger/Cofree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/Cofree.lean): `CofreeDagger`, `CofreeDagger.{homMul, proj, lift, map}`, `Cat.cofreeDagger`, `DaggerCat.forgetToCatAdjCofree`, `DaggerCat.cofreeMonad`.
- [`PaperLib/CategoryTheory/Dagger/ZigzagPath.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/ZigzagPath.lean) & [`Free.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/Dagger/Free.lean): `ZigzagDagger`, `PreZigzag`, `normalForm`, `ZigzagDagger.{incl, lift, map}`, `Cat.freeDagger`, `DaggerCat.freeAdjForget`, `DaggerCat.freeComonad`, `Fin 2` and `SingleObj (Multiplicative ℤ)` separating witnesses.
- [`PaperLib/GroupTheory/Semigroup/ReesQuotient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Semigroup/ReesQuotient.lean) & `Mathlib.Algebra.Group.Semigroup.Basic`: `Semigroup.IsRectangularBand`, `Semigroup.GreenL`, `Semigroup.GreenR`, `IsRectangularBand.mulEquivProd`.

---

## Source-to-Lean Correspondence

| Section / Result (`main.tex`) | Mathematical Content | Primary Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Sec. 2 (Eq. (3)) | Dagger functors, strict dagger isomorphisms, inverse closure | `isDagger_inv_of_strictCatIso`, `strictDaggerIsoOfStrictCatIso` | [`Section2.lean`](Papers/arxiv_2609_14285/Section2.lean) |
| Sec. 3 (Definition 3.1, Eq. (5)) | Universal property of cofree dagger categories | `IsCofreeOver`, `IsCofree`, `cofreeLift` | [`Defs.lean`](Papers/arxiv_2609_14285/Defs.lean) |
| Lemma 3.2 (i)–(iii) | Uniqueness & invariance under strict isos | `cofreeUniqueDaggerIso`, `isCofreeOver_of_strictDaggerIso`, `isCofreeOver_comp_strictCatIso` | [`Section2.lean`](Papers/arxiv_2609_14285/Section2.lean) |
| Lemma 3.3, Lemma 3.4 | Opposite-base invariance & cofreeness over image category | `isCofreeOver_daggerToOp`, `isCofreeOver_imageFactor` | [`Section2.lean`](Papers/arxiv_2609_14285/Section2.lean) |
| Sec. 3.1 (Proposition 3.5–Lemma 3.9) | Canonical `CofreeDagger B`, strict iso characterization, object bijections, image hom-sets | `isCofreeOver_cofreeDaggerProj`, `isCofree_iff_exists_strictDaggerIso`, `cofreeObjEquiv`, `cofreeBaseObjEquiv`, `strictDaggerIsoCofreeDaggerImageCategory` | [`Section2.lean`](Papers/arxiv_2609_14285/Section2.lean) |
| Sec. 3.2 (Definition 3.10–Lemma 3.13) | Rectangular banded dagger categories, interchange, opposite band, Green's $\mathcal{R}$ quotient `BandQuot` | `RectangularBanded`, `RectangularBanded.op`, `BandQuot`, `BandQuot.proj`, `exists_rectangularBanded_op` | [`CofreeDefs.lean`](Papers/arxiv_2609_14285/CofreeDefs.lean), [`Section3RectangularBand.lean`](Papers/arxiv_2609_14285/Section3RectangularBand.lean) |
| Sec. 3.2 (`main.tex:351–352`) | Clifford decomposition `(X ⟶ Y) ≃* L × R` | `homBandDecomp` | [`Witnesses.lean`](Papers/arxiv_2609_14285/Witnesses.lean) |
| Proposition 3.14–Proposition 3.17 | Cofreeness over `BandQuot D`, transport & extraction of band structure | `isCofreeOver_bandQuotProj`, `rectangularBandedOfStrictDaggerIso`, `rectangularBandedOfIsCofreeOver` | [`Section3RectangularBand.lean`](Papers/arxiv_2609_14285/Section3RectangularBand.lean) |
| Theorem 3.19–Corollary 3.23 | `IsCofree D ↔ Nonempty (RectangularBanded D)`, round-trip & `BandQuot D ≅ E.ImageCategory` | `isCofree_iff_nonempty_rectangularBanded`, `bandQuotStrictCatIsoImageCategory`, `rectangularBandedOfIsCofreeOver_imageFactor_eq` | [`Section3RectangularBand.lean`](Papers/arxiv_2609_14285/Section3RectangularBand.lean) |
| Sec. 3.3 (Definition 3.24–Corollary 3.27) | `C`-algebra laws, cofree `C`-algebras, sharp `D_B` | `isCAlgebraStr_iff_eqs`, `cAlgFunctorOfIsCofreeOver`, `sharpCofreeDBFunctor_isCAlgebraStr` | [`Section3CAlgebras.lean`](Papers/arxiv_2609_14285/Section3CAlgebras.lean), [`Errata.lean`](Papers/arxiv_2609_14285/Errata.lean) |
| Proposition 3.28–Theorem 3.33 | Bijection `RectangularBanded D ≃ IsCAlgebraStr`, three-way TFAE | `rectangularBandedEquivIsCAlgebraStr`, `isCofree_tfae`, `isCofree_iff_isCAlgebra` | [`Section3CAlgebras.lean`](Papers/arxiv_2609_14285/Section3CAlgebras.lean) |
| Sec. 3.3 (Definitions 3.34–3.35, Lemma 3.36–Theorem 3.38, closing remark) | `RBDAG ≅ C-ALG ≌ cofreeMonad.Algebra` and non-monadicity of `Cat.cofreeDagger.{v, u}` (any `(v, u)`) | `rbDaggerCatStrictIsoCAlgDaggerCat`, `rbDaggerCatEquivCofreeMonadAlgebra`, `cofreeComparison_essSurj`, `not_monadicRightAdjoint_cofreeDagger` | [`Section3CAlgebras.lean`](Papers/arxiv_2609_14285/Section3CAlgebras.lean), [`Errata.lean`](Papers/arxiv_2609_14285/Errata.lean) |
| Sec. 4 (Definition 4.1–Lemma 4.3) | Universal property, uniqueness, strict iso & opposite base invariance | `IsFreeOver`, `freeExtend`, `freeUniqueDaggerIso`, `isFreeOver_of_strictDaggerIso`, `isFreeOver_daggerFromOp` | [`Defs.lean`](Papers/arxiv_2609_14285/Defs.lean), [`Section4FreeZigzag.lean`](Papers/arxiv_2609_14285/Section4FreeZigzag.lean) |
| Sec. 4.1 (Proposition 4.4–Corollary 4.12) | Canonical `ZigzagDagger B`, normal form, object bijections, faithfulness, `B ≅ N.ImageCategory` | `isFreeOver_zigzagDaggerIncl`, `zigzagDagger_existsUnique_normalForm`, `faithful_of_isFreeOver`, `isFreeOver_imageIncl_of_isFreeOver` | [`Section4FreeZigzag.lean`](Papers/arxiv_2609_14285/Section4FreeZigzag.lean) |
| Sec. 4.2 (Definition 4.13–Lemma 4.18) | `ZigzagStructure`, elementary zig/zag calculus, adjoint reversal, dual `zag` structure | `ZigzagStructure`, `zig_iff_decomp_eq`, `zig_and_isZag_iff_isIdHom`, `ZigzagStructure.zag`, `decomp_dagger_eq` | [`FreeDefs.lean`](Papers/arxiv_2609_14285/FreeDefs.lean), [`Section4ZigzagDecomp.lean`](Papers/arxiv_2609_14285/Section4ZigzagDecomp.lean), [`Witnesses.lean`](Papers/arxiv_2609_14285/Witnesses.lean) |
| Proposition 4.19–Proposition 4.21 & Sec. 4.2 inverses | Freeness over `ZigCat D`, explicit `freeExtend`, `IsFree D ↔ Nonempty (ZigzagStructure D)`, inverses | `isFreeOver_inclZig`, `freeExtend_inclZig_map`, `zigzagStructureOfIsFreeOver`, `isFree_iff_nonempty_zigzagStructure`, `zigCatStrictCatIsoBase` | [`Section4ZigzagDecomp.lean`](Papers/arxiv_2609_14285/Section4ZigzagDecomp.lean) |
| Sec. 4.3 ($\mathsf{Z}$-coalgebras & free characterization) | Unpacking `Z`-coalgebras, `ZigzagStructure D ≃ IsZCoalgStr`, three-way TFAE (on `DaggerCat.{u, u}`) | `IsZCoalgStr.eval_normalForm`, `zigzagStructureEquivIsZCoalgStr`, `isFree_tfae`, `isFree_iff_isZCoalg` | [`Section4ZCoalgebras.lean`](Papers/arxiv_2609_14285/Section4ZCoalgebras.lean) |
| Sec. 4.3 (zigzag functors & comonadicity) | `ZZDAG.{u, u} ≅ Z-COALG.{u} ≃ CAT.{u, u}` and comonadicity of `Cat.freeDagger.{u, u}` | `zCoalgFunctorOfZigzag_comp_map`, `zzDaggerCatStrictIsoZCoalgDaggerCat`, `isEquivalence_comparison_freeAdjForget`, `comonadicLeftAdjoint_freeDagger` | [`Section4ZCoalgebras.lean`](Papers/arxiv_2609_14285/Section4ZCoalgebras.lean) |
| Remarks & separation witnesses | Properness on `Fin 2`, distinct `C`-algebras, non-cofree & non-free dagger category | `not_nonempty_equiv_bandQuot_cofreeDagger_finTwo`, `cofreeInt_joint_witness`, `zigzagInt_joint_witness`, `idDaggerSingleObjInt_witness` | [`Witnesses.lean`](Papers/arxiv_2609_14285/Witnesses.lean) |
| Errata 1–4 (`main.tex:395, 647, 787, 1291`) | Counterexamples & sharp repairs | `erratum_greenL_not_iff_mul_eq_right_or_swap`, `erratum_literalCofreeDB_not_isCAlgebraStr`, `erratum_comparison_not_full`, `erratum_zigzagFunctor_decomp_ne_map` | [`Errata.lean`](Papers/arxiv_2609_14285/Errata.lean) |

## Formalization Notes

**Source**: Jean-Simon Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285v1` (`main.tex`).

During formalization, four localized mathematical discrepancies and several minor typographical slips were identified in `main.tex`. Every affected statement is minor and localized: all main theorems, equivalences, category isomorphisms, non-monadicity of the cofree dagger functor, and comonadicity of the free dagger functor hold as stated and are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Concrete counterexamples on canonical carriers and sharp repaired formulations for all four mathematical items are formally proved in [`Papers/arxiv_2609_14285/Errata.lean`](Papers/arxiv_2609_14285/Errata.lean).

---

### 1. Mathematical Discrepancies (Witnessed and Repaired in `Errata.lean`)

### Erratum 1: Green's $\mathcal{L}_\ast$ vs $\mathcal{R}_\ast$ on Rectangular Bands (Section 3.2, Eq. (17), `main.tex:393–396`)

- **Source text**: `main.tex:393` correctly recalls that in a rectangular band $(B, \ast)$, $x \ast y = x \iff y \ast x = y$ characterizes Green's $\mathcal{L}_\ast$-relation (a right congruence). Equation (17) (`main.tex:395`) then writes:
  $$x \mathrel{\mathcal{L}_\ast} y \iff x \ast y = y \text{ or } y \ast x = x.$$
- **Issue**: In a semigroup $(B, \ast)$, the condition $x \ast y = y \iff y \ast x = x$ characterizes Green's $\mathcal{R}$-relation ($\mathcal{R}_\ast$, a left congruence), not Green's $\mathcal{L}$-relation ($\mathcal{L}_\ast$, where $x \ast y = x \iff y \ast x = y$). Notice also that the subsequent quotient category $\mathbb{D}_{\mathcal{L}_\ast}$ (`main.tex:411`) actually uses $(g_1 \circ f_1) \ast (g_2 \circ f_2) = g_1 \circ f_1$, i.e., $a \ast b = a$ (Green's $\mathcal{L}$-relation), even though line 411 cites Eq. (17).
- **Formal refutation and repair (`Errata.lean`)**:
  - `Papers.arxiv_2609_14285.erratum_greenL_not_iff_mul_eq_right` and `Papers.arxiv_2609_14285.erratum_greenL_not_iff_mul_eq_right_or_swap`: on endomorphisms of `CofreeDagger (SingleObj (Multiplicative ℤ))`, there exist morphisms satisfying `x * y = y` that are not $\mathcal{L}$-related.
  - `Papers.arxiv_2609_14285.erratum_greenL_and_not_mul_eq_right_or_swap`: on `Semigroup.LeftZeroSemigroup ℤ × Semigroup.RightZeroSemigroup ℤ`, there exist $\mathcal{L}$-related elements with neither `x * y = y` nor `y * x = x`.
  - `Papers.arxiv_2609_14285.erratum_not_forall_greenL_iff_mul_eq_right_or_swap`: literal universal negation of Eq. (17).
  - Sharp repairs: `Papers.arxiv_2609_14285.greenL_iff_of_isRectangularBand` (`Semigroup.GreenL a b ↔ a * b = a`), `Papers.arxiv_2609_14285.greenL_iff_swap_of_isRectangularBand`, and `Papers.arxiv_2609_14285.greenR_iff_mul_eq_right_or_swap_of_isRectangularBand`. (In `CofreeDefs.lean` and `Section3RectangularBand.lean`, `BandQuot` consistently uses `Semigroup.GreenR` to match the component-projection convention `p.fst = q.fst` on `CofreeDagger`.)
- **Downstream impact**: None; Lemma 3.13 and all of Section 3.2 hold as stated.

### Erratum 2: Explicit Formula for $\mathcal{D}_{\mathbb{B}} : \mathsf{C}[\mathsf{C}[\mathbb{B}]] \to \mathsf{C}[\mathbb{B}]$ (Corollary 3.27, `main.tex:647`)

- **Source text**: Corollary 3.27 (`main.tex:647`) defines $\mathcal{D}_\mathbb{B} := \mathcal{D}_{\mathcal{E}_\mathbb{B}}$ and writes explicitly on morphisms $\mathcal{D}_\mathbb{B}((f, g), (h, k)) = (f, k)$.
- **Issue**: In $\mathsf{C}[\mathsf{C}[\mathbb{B}]](A, B)$, a morphism $((f, g), (h, k))$ consists of $(f, g) : A \to B$ in $\mathsf{C}[\mathbb{B}]$ (so $f : A \to B$ and $g : B \to A$ in $\mathbb{B}$) together with $(h, k) : B \to A$ in $\mathsf{C}[\mathbb{B}]$ (so $h : B \to A$ and $k : A \to B$ in $\mathbb{B}$). Consequently, $(f, k)$ has $k : A \to B$ rather than $B \to A$ and is ill-typed when $A \neq B$. Moreover, even when $\mathbb{B}$ has a single commutative object (so $(f, k)$ is well-typed and functorial), $((f, g), (h, k)) \mapsto (f, k)$ fails to be a dagger functor, violates the $\mathsf{C}$-algebra unit law, and differs from the true universal lift $\mathcal{D}_{\mathcal{E}_\mathbb{B}} = \mathsf{C}[\mathcal{E}_\mathbb{B}]$ sending $((f, g), (h, k)) \mapsto (f, h)$.
- **Formal refutation and repair (`Errata.lean` and `Section3CAlgebras.lean`)**:
  - `Papers.arxiv_2609_14285.literalCofreeDBFunctor` realizes $((f, g), (h, k)) \mapsto (f, k)$ as a functor on the commutative single-object category `SingleObj (Multiplicative ℤ)`.
  - `Papers.arxiv_2609_14285.erratum_literalCofreeDB_not_isDagger`: proves `¬ literalCofreeDBFunctor.IsDagger`.
  - `Papers.arxiv_2609_14285.erratum_literalCofreeDB_not_isCAlgebraStr`: proves `¬ IsCAlgebraStr literalCofreeDBFunctor` and failure of the algebra unit law.
  - `Papers.arxiv_2609_14285.erratum_literalCofreeDB_ne_sharp` and `Papers.arxiv_2609_14285.erratum_literalCofreeDB_ne_cofreeMonad_mu`: proves it differs from `sharpCofreeDBFunctor` and `(DaggerCat.cofreeMonad.μ.app _).toFunctor`.
  - Sharp repair: `Papers.arxiv_2609_14285.sharpCofreeDBFunctor B := CofreeDagger.map (CofreeDagger.proj B)` sending `((f, g), (h, k)) ↦ (f, h)`, together with `Papers.arxiv_2609_14285.sharpCofreeDBFunctor_isCAlgebraStr` and `Papers.arxiv_2609_14285.cAlgFunctorOfIsCofreeOver_cofreeDaggerProj`.
- **Downstream impact**: None; all subsequent theorems in Section 3.3 use the universal definition $\mathcal{D}_{\mathcal{E}_\mathbb{B}} = \mathsf{C}[\mathcal{E}_\mathbb{B}]$ and hold cleanly.

### Erratum 3: Fullness and Terminology of the Monad Comparison Functor (Section 3.3 Closing Remark, `main.tex:787`)

- **Source text**: `main.tex:787` remarks: *"However the forgetful functor's right adjoint $\mathsf{C}: \mathsf{CAT} \to \mathsf{DAG}$ is not comonadic since the comparison functor between $\mathsf{CAT}$ and $\mathsf{C}\text{-}\mathsf{ALG}$ is not an equivalence (while it is essentially surjective and full, it is not faithful)."*
- **Issue**: Two localized slips appear in this remark:
  1. Because $\mathsf{C}$ is a right adjoint inducing the monad $\mathsf{C}$ on $\mathsf{DAG}$, the property that fails is **monadicity** (written as "not comonadic").
  2. The comparison functor $\mathsf{CAT} \to \mathsf{C}\text{-}\mathsf{ALG}$ is **not full** (in addition to not being faithful), even though it is indeed essentially surjective. Concretely, in any universe pair `(v, u)`, the universe-lifted two-object preorder `ULiftHom.{v} (ULift.{u} (Fin 2))` and discrete two-object category `ULiftHom.{v} (ULift.{u} (Discrete (Fin 2)))` yield `CofreeDagger` categories with only identity morphisms that are isomorphic in `CAlgDaggerCat.{v, u}`, yet no functor between them induces that isomorphism (there is no morphism `0 ⟶ 1` in `Discrete (Fin 2)`).
- **Formal refutation and repair (`Errata.lean` and `Section3CAlgebras.lean`)**:
  - `Papers.arxiv_2609_14285.erratum_comparison_not_full` and `Papers.arxiv_2609_14285.erratum_monadComparison_not_full`: refutation of fullness for `cofreeComparison.{v, u}` and `Monad.comparison DaggerCat.forgetToCatAdjCofree.{v, u}`.
  - `Papers.arxiv_2609_14285.comparison_not_faithful` and `Papers.arxiv_2609_14285.monadComparison_not_faithful`: confirmation of non-faithfulness for arbitrary `(v, u)`.
  - `Papers.arxiv_2609_14285.cofreeComparison_essSurj`: confirmation of essential surjectivity for arbitrary `(v, u)`.
  - `Papers.arxiv_2609_14285.not_isEquivalence_cofreeComparison` and `Papers.arxiv_2609_14285.not_monadicRightAdjoint_cofreeDagger`: proof of non-monadicity of `Cat.cofreeDagger.{v, u}` for arbitrary `(v, u)`.
- **Downstream impact**: None; this remark concludes Section 3.3.

### Erratum 4: Zigzag Functors Need Not Preserve Zigzag Decompositions Entrywise (Section 4.3, `main.tex:1289–1292`)

- **Source text**: In the proof of the Section 4.3 lemma at `main.tex:1287–1299` (showing that every zigzag dagger functor $\mathcal{F} : (\mathbb{D}_1, \dagger, \mathsf{Zig}_1) \to (\mathbb{D}_2, \dagger, \mathsf{Zig}_2)$ is a $\mathsf{Z}$-coalgebra functor), `main.tex:1289–1292` asserts that $\mathcal{F}$ preserves true zigs, true zags, and zigzag decompositions entrywise:
  $$\mathcal{Z}[\mathcal{F}(f)]_i = \mathcal{F}(\mathcal{Z}[f]_i), \qquad {}_i\mathcal{Z}[\mathcal{F}(f)] = \mathcal{F}({}_i\mathcal{Z}[f]).$$
- **Issue**: While a zigzag dagger functor preserves zigs and zags, it need not reflect non-zigs or non-zags unless it is faithful on pairs of zigs/zags: a non-faithful zigzag dagger functor can collapse a true zig (or true zag) into an identity (both a zig and a zag), forcing cancellations that shorten the zigzag decomposition in $\mathbb{D}_2$.
- **Formal refutation (`Errata.lean`)**:
  - `Papers.arxiv_2609_14285.zigzagCollapseFunctor`: `ZigzagDagger.map` applied to `Fin 2 ⥤ Discrete Unit` is a zigzag dagger functor (`PreservesZig`).
  - `Papers.arxiv_2609_14285.erratum_zigzagFunctor_not_preserves_isTrueZig`: sends the true zig `(ZigzagDagger.incl (Fin 2)).map (0 ⟶ 1)` to an identity morphism (not a true zig).
  - `Papers.arxiv_2609_14285.erratum_zigzagFunctor_decomp_ne_map` and `Papers.arxiv_2609_14285.erratum_zigzagFunctor_not_preserves_decomp`: collapses a length-2 normal zigzag decomposition in `ZigzagDagger (Fin 2)` to length 1 in `ZigzagDagger (Discrete Unit)`, directly refuting the entrywise decomposition identity.
- **Downstream impact and repaired proof (`Section4ZCoalgebras.lean`)**: The lemma statement itself at `main.tex:1287` ($\mathsf{Z}[\mathcal{F}] \circ \mathcal{W}_{\mathsf{Zig}_1} = \mathcal{W}_{\mathsf{Zig}_2} \circ \mathcal{F}$) is completely true! In `Papers.arxiv_2609_14285.zCoalgFunctorOfZigzag_comp_map`, it is proved cleanly without entrywise decomposition preservation via the universal property of `inclZig D₁`: both sides are dagger functors `D₁ ⥤ ZigzagDagger D₂` that agree on the generating subcategory `ZigCat D₁` (mapping every zig `f` to `(ZigzagDagger.incl D₂).map (F.map f)`).

---

### 2. Minor Typographical and Cross-Reference Notes

The following localized typesetting, formula, and citation slips in `main.tex` were handled seamlessly during formalization and do not affect the truth of any statements:

- **`main.tex:890` (Lemma 4.7 (ii))**: writes *"cofree dagger category"* twice in place of *"free dagger category"* (`freeBaseObjEquiv` in `Section4FreeZigzag.lean`).
- **`main.tex:916` (Corollary 4.10 proof)**: uses $\mathbb{N}$ / $\mathbb{N}^\sharp$ / $\mathbb{N}_\mathbb{B}$ for $\mathcal{N}$ / $\mathcal{N}^\sharp$ / $\mathcal{N}_\mathbb{B}$ and cites Corollary 3.6 instead of Corollary 4.5.
- **`main.tex:921` (Lemma 4.11)**: writes $(\mathbb{D}, \dagger, \overline{\mathcal{N}})$ at the end instead of $(\mathbb{D}, \dagger, \mathcal{I}_\mathcal{N})$ (`isFreeOver_imageIncl_of_isFreeOver` in `Section4FreeZigzag.lean`).
- **`main.tex:1003` (Lemma 4.16 proof)**: writes $(f, \mathsf{id}_B)$ in place of $(\mathsf{id}_B, f)$ (`zig_iff_decomp_eq` in `Section4ZigzagDecomp.lean`).
- **`main.tex:1034` (Lemma 4.18 proof)**: in the four-case construction of the `Zag` decomposition, the case where $\mathcal{Z}[f]_1$ is not a true zig and ${}_n\mathcal{Z}[f]$ is not a true zag cannot drop both entries when $n = 1$ (where $\mathcal{Z}[\mathsf{id}_A] = (\mathsf{id}_A, \mathsf{id}_A)$ would become empty); for $n = 1$ the `Zag` decomposition remains $(\mathsf{id}_A, \mathsf{id}_A)$ (`ZigzagStructure.zag` in `Section4ZigzagDecomp.lean`).
- **`main.tex:1063` (Proposition 4.19 proof)**: writes ${}_i f$ as true zags in place of ${}_i f^\dagger$ (`isFreeOver_inclZig` in `Section4ZigzagDecomp.lean`).
- **`main.tex:1076` (Corollary 4.20 statement)**: writes $\mathcal{F}({}_i\mathcal{Z}[f])^\dagger$ without the inner dagger on ${}_i\mathcal{Z}[f]$, even though ${}_i\mathcal{Z}[f]$ is a zag and only ${}_i\mathcal{Z}[f]^\dagger$ lies in $\mathbb{D}_{\mathsf{Zig}}$ (written accurately as ${}_i\mathcal{Z}[f]^\dagger$ in the proof at `main.tex:1081`). Formalized with the sharp inner dagger $\mathcal{F}({}_i\mathcal{Z}[f]^\dagger)^\dagger$ in `AltZigzag.evalZig` and `freeExtend_inclZig_map` (`Section4ZigzagDecomp.lean`).
- **`main.tex:1100, 1106` (Proposition 4.21 proof)**: cites Corollary 3.6 instead of Corollary 4.5.
- **`main.tex:1130` (Section 4.2 proposition on $\mathbb{D}_{\mathsf{Zig}_\mathcal{N}} \cong \mathbb{B}$)**: cites Lemma 4.9 instead of Corollary 4.10.
- **`main.tex:1146` (Section 4.3 comonad diagram)**: swaps $\mathcal{N}_{(\mathbb{D}, \dagger)}$ and $\mathcal{E}_\mathbb{D}$ on the left diagram and writes $\mathcal{N}_{\mathsf{C}[\mathbb{D}]}$ instead of $\mathcal{N}_{\mathsf{Z}[\mathbb{D}]}$ on the right diagram.
- **`main.tex:1160` (Section 4.3 $\mathsf{Z}$-coalgebra diagram)**: writes $(\mathsf{Z}[\mathbb{D}], \dagger)$ at the top-left corner of the coassociativity square in place of $(\mathbb{D}, \dagger)$.
- **`main.tex:1173, 1224` (Section 4.3 $\mathsf{Z}$-coalgebra decomposition equations)**: omits $\dagger$ on the rightmost ${}_1\mathcal{W}(f)$ factor (`IsZCoalgStr.eval_normalForm` in `Section4ZCoalgebras.lean`).
- **`main.tex:1321` (Section 4.3 comonadicity proof)**: writes $\mathsf{Z}[\mathcal{G} \circ \mathbb{N}_{\mathbb{B}_1}]$ (with $\mathbb{N}$ in place of $\mathcal{N}$) without explicitly factoring $\mathcal{G} \circ \mathcal{N}_{\mathbb{B}_1}$ through $\mathcal{N}_{\mathbb{B}_2}$ (handled via `preservesZig_of_zCoalgHom` in `Section4ZCoalgebras.lean`), and writes $[\mathsf{id}, \mathcal{F}_1(f)]$ on both sides of the faithfulness chain in place of $[\mathsf{id}, \mathcal{F}_2(f)]$ on the right (`comparison_freeAdjForget_faithful` in `Section4ZCoalgebras.lean`).
