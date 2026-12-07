# The space of two-dimensional vectors over a four-dimensional division algebra over $\mathbf{F}_2$ (`arXiv:2607.20932`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daisuke Tambara's paper *"The space of two-dimensional vectors over a four-dimensional division algebra over $\mathbf{F}_2$"* (`arXiv:2607.20932`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The space of two-dimensional vectors over a four-dimensional division algebra over $F_2$*
- **Author(s)**: Daisuke Tambara
- **Copyright**: Copyright © 2026 Daisuke Tambara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20932 (`arXiv:2607.20932v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- Every compiled definition, construction, lemma, proposition, theorem, and proof in `fddaf2.tex` (Introduction Theorems 1 and 2, and Sections 1–6) is formalized in `namespace Papers.arxiv_2607_20932` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- For a nonassociative $F$-algebra $A$ acting on $A \times A$ by left multiplication $a(x, y) = (ax, ay)$, the formalization characterizes when $A(x, y) = A(x', y')$ holds for:
  1. the four-dimensional algebra $A = E \oplus E$ of **type V** associated with any quadratic field extension $E/F$ (Theorem 2.1, proved via scalar extension to the split algebra $\tilde{A} = (F \times F) \oplus (F \times F)$ in Sections 3–5), and its specialization to $F = \mathbf{F}_2$, $E = \mathbf{F}_4$ (Introduction Theorem 1);
  2. the four-dimensional division algebra $A = E \oplus E$ of **type W** associated with any quadratic field extension $E/F$ and $\omega \in E \setminus F$ (Theorem 2.2 / Theorem 6.4, proved via the two-dimensional nucleus $A_0 = E \oplus 0 \cong E$ in Section 6), and its specialization to $F = \mathbf{F}_2$, $E = \mathbf{F}_4$ (Introduction Theorem 2).
- The Kleinfeld–Knuth classification of four-dimensional nonassociative division algebras over $\mathbf{F}_2$ up to isotopy is cited in the Introduction (`fddaf2.tex:50-71`) solely as historical motivation for considering Knuth's systems $V$ and $W$.

## Module Map

- [`Papers/arxiv_2607_20932.lean`](Papers/arxiv_2607_20932/): Umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2607_20932/Defs.lean`](Papers/arxiv_2607_20932/Defs.lean): Left-orbit submodules `leftOrbitSubmodule`, right-multiplication inverse criterion (Proposition 1.1), Albert isotopy invariance, quadratic extension norm/automorphism properties, `TypeVAlgebra`, `TypeWAlgebra`, `SplitTypeVAlgebra`, right-multiplication matrix $M_{c,d}$ and its determinant, condition $(\star)$, base-change isomorphism $K \otimes_F A \simeqₗ[K] \tilde{A}_K$, and right-multiplication invertibility for type V.
- [`Papers/arxiv_2607_20932/SplitTypeV/Setup.lean`](Papers/arxiv_2607_20932/SplitTypeV/Setup.lean): Adjugate $\tilde{M}_{c,d}$, $K = \tilde{M}_{c,d} M_{a,b}$, $H = M_{c,d}^{-1} M_{a,b}$, explicit entry formulas `(1)`, Lemmas 4.2–4.4, sufficiency of conditions `(i)`–`(iv)`, and Case (1) ($h_{21} \ne 0, h_{12} \ne 0$) of Theorem 4.1.
- [`Papers/arxiv_2607_20932/SplitTypeV/CaseTwoThree.lean`](Papers/arxiv_2607_20932/SplitTypeV/CaseTwoThree.lean): Cases (2) ($h_{21} = 0, h_{12} \ne 0$) and (3) ($h_{21} \ne 0, h_{12} = 0$, via swap conjugation $T$) of Theorem 4.1.
- [`Papers/arxiv_2607_20932/SplitTypeV/CaseFour.lean`](Papers/arxiv_2607_20932/SplitTypeV/CaseFour.lean): Case (4) ($h_{21} = 0, h_{12} = 0$) of Theorem 4.1, symmetrical condition `(iv)` (`SplitTypeVCond4Symm`), Proposition 4.6, and Proposition 4.7.
- [`Papers/arxiv_2607_20932/TypeV.lean`](Papers/arxiv_2607_20932/TypeV.lean): Theorem 4.1, Theorem 4.5, left-multiplication determinant and division-ring criteria for `TypeVAlgebra`, four-dimensional $F$-basis, Section 5 Galois descent, Theorem 2.1, and Introduction Theorem 1 over $\mathbf{F}_4 / \mathbf{F}_2$.
- [`Papers/arxiv_2607_20932/TypeW.lean`](Papers/arxiv_2607_20932/TypeW.lean): Base subalgebra $A_0 \cong E$ and nucleus inclusion $A_0 \subseteq N(A)$, left/right multiplication invertibility and division-ring proof for `TypeWAlgebra`, four-dimensional $F$-basis, Lemma 6.1, Propositions 6.2 and 6.3, Theorems 6.4 and 2.2, and Introduction Theorem 2 over $\mathbf{F}_4 / \mathbf{F}_2$.

## Source Correspondence

| Paper Location (`fddaf2.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Introduction, Theorem 1 (lines 75–97) | `leftOrbitSubmodule_typeV_f4_eq_iff` | `TypeV.lean` |
| Introduction, Theorem 2 (lines 101–115) | `leftOrbitSubmodule_typeW_f4_eq_iff` | `TypeW.lean` |
| Section 1, Proposition 1.1 (lines 160–167) | `leftOrbitSubmodule_eq_iff_mulRight_inv`, `mulRight_inv_eq_iff_mul_inv_eq` | `Defs.lean` |
| Section 1, Isotopy invariance (lines 187–190) | `leftOrbitSubmodule_eq_iff_of_isotopy` | `Defs.lean` |
| Section 1, Type V determinant & division ring (lines 123, 213–215) | `isUnit_mulRight_typeV_iff`, `TypeVAlgebra.isUnit_mulLeft_iff`, `TypeVAlgebra.isDivisionRing_of_quad_no_root`, `TypeVAlgebra.isDivisionRing_iff_quad_no_root`, `TypeVAlgebra.isDivisionRing_f4` | `Defs.lean`, `TypeV.lean` |
| Section 1, Type W determinant & division ring (lines 217–220) | `TypeWAlgebra.det_formula_ne_zero`, `TypeWAlgebra.isUnit_mulLeft`, `TypeWAlgebra.isUnit_mulRight`, `TypeWAlgebra.isDivisionRing` | `TypeW.lean` |
| Section 1, Weak nucleus & nucleus (lines 224–228) | `TypeVAlgebra.subalgebraBase`, `TypeVAlgebra.weak_nucleus_assoc`, `TypeWAlgebra.subalgebraBase`, `TypeWAlgebra.nucleus_assoc`, `TypeWAlgebra.subalgebraBase_le_nucleus`, `TypeWAlgebra.nucleus_eq_subalgebraBase` | `Defs.lean`, `TypeW.lean` |
| Section 2, Theorem 2.1 (lines 237–261) | `leftOrbitSubmodule_typeV_eq_iff`, `typeVCond4_mul_eq` | `TypeV.lean` |
| Section 2, Theorem 2.2 (lines 275–287) | `leftOrbitSubmodule_typeW_eq_iff` | `TypeW.lean` |
| Section 3, Split type V matrix & splitting (lines 326–364) | `splitTypeVMat`, `splitTypeVCoordEquiv_mul_right`, `det_splitTypeVMat`, `isUnit_mulRight_splitTypeV_iff`, `toSplitTypeV`, `baseChangeSplitTypeVLinearEquiv` | `Defs.lean` |
| Section 4, Theorem 4.1 (lines 383–405) | `splitTypeVMat_inv_mul_eq_iff`, `splitTypeVHMat_eq_of_cond`, `splitTypeV_necessity_case1`..`splitTypeV_necessity_case4` | `SplitTypeV/Setup.lean`, `SplitTypeV/CaseTwoThree.lean`, `SplitTypeV/CaseFour.lean`, `TypeV.lean` |
| Section 4, Lemma 4.2 (lines 584–591) | `k21_ne_zero_iff`, `k12_ne_zero_iff`, `k41_ne_zero_iff`, `k32_ne_zero_iff` | `SplitTypeV/Setup.lean` |
| Section 4, Lemma 4.3 (lines 593–596) | `h12_ne_zero_h21_eq_zero_imp` | `SplitTypeV/Setup.lean` |
| Section 4, Lemma 4.4 (lines 616–624) | `h21_eq_zero_c'_zero_imp_h23_zero`, `h21_eq_zero_d'_zero_imp_h23_zero` | `SplitTypeV/Setup.lean` |
| Section 4, Theorem 4.5 (lines 1585–1608) | `splitTypeVMat_inv_mul_eq_iff_symm`, `splitTypeVCond4Symm_mul_eq` | `SplitTypeV/CaseFour.lean`, `TypeV.lean` |
| Section 4, Proposition 4.6 (lines 1634–1636) | `splitTypeVCond4_all_ne_zero`, `splitTypeVCond4Symm_all_ne_zero` | `SplitTypeV/CaseFour.lean` |
| Section 4, Proposition 4.7 (lines 1648–1651) | `splitTypeVCond4_iff_symm` | `SplitTypeV/CaseFour.lean` |
| Section 6, Lemma 6.1 (lines 1940–1942) | `TypeWAlgebra.j_mul_j_assoc_iff` | `TypeW.lean` |
| Section 6, Proposition 6.2 (lines 1946–1949) | `leftOrbitSubmodule_typeW_smul_left` | `TypeW.lean` |
| Section 6, Proposition 6.3 (lines 1962–1966) | `leftOrbitSubmodule_typeW_gl2_equiv`, `leftOrbitSubmodule_typeW_gl2_eq_iff` | `TypeW.lean` |
| Section 6, Theorem 6.4 (lines 1974–1983) | `leftOrbitSubmodule_typeW_eq_iff` | `TypeW.lean` |
