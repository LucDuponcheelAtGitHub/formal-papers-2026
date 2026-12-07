# Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete Description

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete Description*
- **Author(s)**: Leonid A. Kurdachenko, Oleksandr O. Pypka, Mykola M. Semko
- **Copyright**: Copyright © 2026 Leonid A. Kurdachenko, Oleksandr O. Pypka, Mykola M. Semko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24320 (`arXiv:2609.24320v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2609.24320`, which
determines the automorphism groups $\operatorname{Aut}(L)$—both as explicit $3 \times 3$ matrix
subgroups of $\operatorname{GL}_3(F)$ in canonical bases and as abstract direct and semidirect
products—for all three-dimensional non-Lie left Leibniz algebras over an arbitrary field $F$
(including $\operatorname{char} F = 2$).

Specifically, the formalization establishes:

1. **General Leibniz Automorphism Preliminaries (Section 2)**: Every automorphism preserves the
   Leibniz kernel $\operatorname{Leib}(L)$, derived ideal $[L, L]$, left center $\zeta^{\mathrm{left}}(L)$,
   right center $\zeta^{\mathrm{right}}(L)$, and center $\zeta(L)$ (`Lemma 2.1`), and for any
   $\operatorname{Aut}(L)$-invariant subspace or ideal $A \le L$, both the pointwise centralizer
   $C_G(A)$ and the quotient centralizer $C_G(L / A)$ are normal in $G = \operatorname{Aut}(L)$
   (`Lemma 2.2`).
2. **Sixteen-Type Classification & Canonical Models (Section 2, Table 1, Remark 2.3)**:
   Construction of all sixteen canonical non-Lie left Leibniz algebras $L_1$–$L_{16}(\beta, \gamma)$
   over an arbitrary field $F$, their parameter equivalence isomorphisms, the basis-change
   equivalences reconciling alternative literature presentations (`Remark 2.3`), and the complete
   classification theorem proving that every three-dimensional non-Lie left Leibniz algebra over $F$
   is isomorphic to one of $L_1$–$L_{16}(\beta, \gamma)$.
3. **Nilpotent Algebras with 1D Leibniz Kernel (Section 3, Theorems 3.1–3.3)**:
   Exact matrix descriptions and semidirect product decompositions for $L_1$, $L_2$, $L_3(\alpha)$
   (including the order-two extension at $\alpha = 1$ when $\operatorname{char} F \neq 2$), $L_4$
   (uniform across all characteristics), $L_5(\beta)$, and $L_6(\delta)$ (via multiplicative groups
   of quadratic field extensions `AdjoinRoot`).
4. **Non-Nilpotent Algebras with 1D Leibniz Kernel (Section 4, Theorems 4.1–4.6, Corollary 4.3)**:
   Exact matrix characterizations and direct/semidirect product decompositions for $L_7$,
   $L_8(\lambda)$ in characteristic $2$ (with the square vs. non-square dichotomy), $L_9$ (valid in
   all characteristics, correcting an earlier characteristic-$2$ restriction in the literature),
   $L_{10}(r)$, and $L_{11}$, together with pairwise non-isomorphism of $L_{10}(r_1)$ and
   $L_{10}(r_2)$ for $r_1 \neq r_2$.
5. **Algebras with 2D Leibniz Kernel & Unified Synthesis (Sections 5–6, Theorems 5.1–5.2, Theorem 1.1, Table 2)**:
   Exact matrix descriptions and group decompositions for $L_{12}$, $L_{13}$, the three-regime
   trichotomy for $L_{14}(\rho)$ ($\operatorname{GL}_2(F)$, $F^\times \times F^\times$, and
   $(F^\times \times F^\times) \rtimes C_2$), $L_{15}$, and the two-regime dichotomy for
   $L_{16}(\beta, \gamma)$ ($E^\times$ and $E^\times \rtimes C_2$), culminating in the unified
   theorem `automorphism_group_three_dim_nonLie` (`Theorem 1.1` / `Table 2`) and
   `aut_does_not_determine_isomorphism_type`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_24320` | Umbrella module re-exporting all submodules |
| `Papers.arxiv_2609_24320.Types` | `Lemma 2.1`, `Lemma 2.2`, `Leibniz3`, `Leibniz3.xi`, internal direct/semidirect product equivalences |
| `Papers.arxiv_2609_24320.Models` | Canonical models `L1`–`L16`, `Table 1` parameter equivalences, `Remark 2.3` basis equivalences |
| `Papers.arxiv_2609_24320.Classification` | `SixteenTypeClassification` and `exists_leibnizEquiv_sixteenTypes` |
| `Papers.arxiv_2609_24320.NilpotentDimOne` | Automorphism groups of `L1`, `L2`, `L3(α)`, and `L4` (`Theorems 3.1–3.2`) |
| `Papers.arxiv_2609_24320.NilpotentDimOneAnisotropic` | Automorphism groups of `L5(β)` and `L6(δ)` (`Theorem 3.3`) |
| `Papers.arxiv_2609_24320.NonNilpotentDimOne` | Automorphism groups of `L7`–`L11` (`Theorems 4.1–4.6`, `Corollary 4.3`) |
| `Papers.arxiv_2609_24320.DimTwo` | Automorphism groups of `L12`–`L16(β, γ)` (`Theorems 5.1–5.2`) |
| `Papers.arxiv_2609_24320.Summary` | `MainAutomorphismSummary`, `automorphism_group_three_dim_nonLie` (`Theorem 1.1`, `Table 2`), final remark |
| `PaperLib.Algebra.NonAssociative.Leibniz.Basic` | General left Leibniz rings, algebras, ideals, kernels, and centers |
| `PaperLib.Algebra.NonAssociative.Leibniz.Automorphism` | Automorphism groups, characteristic invariance, fixing subgroups, and `GL` representations |

## Source-to-Lean Correspondence

| Paper Item (`TeX` Label) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm:main`) & Table 2 (`tab:summary`) | `MainAutomorphismSummary`, `automorphism_group_three_dim_nonLie` | `Summary.lean` |
| Lemma 2.1 (`lem:characteristic`) | `aut_characteristic_invariance` | `Types.lean` |
| Lemma 2.2 (`lem:normal`) | `centralizerSubmodule_normal`, `centralizerQuotient_normal` | `Types.lean` |
| Table 1 (`tab:status`) models & parameter equivalences | `L1`–`L16`, `equivL3Inv`, `equivL5Sq`, `equivL8Param`, `equivL14Inv`, `equivL16Scale` | `Models.lean` |
| Section 2 / Table 1 classification | `SixteenTypeClassification`, `exists_leibnizEquiv_sixteenTypes` | `Classification.lean` |
| Remark 2.3 (`rem:basis`) | `equivL2Alt`, `equivL13Alt`, `equivL14Alt`, `equivL15Alt` | `Models.lean` |
| Table 2: $\operatorname{Aut}(L_1)$, $\operatorname{Aut}(L_2)$ | `xi_L1_mem_iff`, `autL1_mulEquiv`, `xi_L2_mem_iff`, `autL2_mulEquiv` | `NilpotentDimOne.lean` |
| Theorem 3.1 (`thm:L3`) | `xi_L3_mem_iff_of_ne_one`, `autL3_mulEquiv_of_ne_one`, `xi_L3_one_mem_iff`, `autL3_one_mulEquiv` | `NilpotentDimOne.lean` |
| Theorem 3.2 (`thm:L4`) | `xi_L4_mem_iff`, `autL4_mulEquiv` | `NilpotentDimOne.lean` |
| Table 2: $\operatorname{Aut}(L_5(\beta))$ | `xi_L5_mem_iff`, `autL5_mulEquiv`, `xi_L5_mem_iff_of_no_root`, `autL5_mulEquiv_of_no_root` | `NilpotentDimOneAnisotropic.lean` |
| Theorem 3.3 (`thm:L6`) | `xi_L6_mem_iff`, `autL6_mulEquiv`, `xi_L6_mem_iff_of_no_root`, `autL6_mulEquiv_of_no_root` | `NilpotentDimOneAnisotropic.lean` |
| Theorem 4.1 (`thm:L7`) | `xi_L7_mem_iff`, `autL7InternalDirectMulEquiv`, `autL7MulEquiv` | `NonNilpotentDimOne.lean` |
| Theorem 4.2 (`thm:L8`) & Corollary 4.3 (`cor:L8`) | `xi_L8_mem_iff`, `autL8MulEquivOfNotIsSquare`, `equivL8ZeroOfIsSquare`, `autL8MulEquivOfIsSquare` | `NonNilpotentDimOne.lean` |
| Theorem 4.4 (`thm:L9`) | `xi_L9_mem_iff`, `autL9InternalDirectMulEquiv`, `autL9MulEquiv` | `NonNilpotentDimOne.lean` |
| Theorem 4.5 (`thm:L10`) | `xi_L10_mem_iff`, `autL10InternalDirectMulEquiv`, `autL10MulEquiv`, `autL10Congr`, `nonempty_autL10Congr` | `NonNilpotentDimOne.lean` |
| Theorem 4.6 (`thm:L11`) | `xi_L11_mem_iff`, `autL11MulEquiv` | `NonNilpotentDimOne.lean` |
| Table 2: $\operatorname{Aut}(L_{12})$, $\operatorname{Aut}(L_{13})$, $\operatorname{Aut}(L_{15})$ | `xi_L12_mem_iff`, `autL12SemidirectMulEquiv`, `xi_L13_mem_iff`, `autL13MulEquiv`, `xi_L15_mem_iff`, `autL15MulEquiv` | `DimTwo.lean` |
| Theorem 5.1 (`thm:L14`) | `xi_L14_one_mem_iff`, `autL14OneMulEquiv`, `xi_L14_generic_mem_iff`, `autL14GenericMulEquiv`, `xi_L14_minus_mem_iff`, `autL14MinusMulEquiv` | `DimTwo.lean` |
| Theorem 5.2 (`thm:L16`) | `beta_ne_zero_of_irreducible`, `xi_L16_generic_mem_iff`, `autL16GenericMulEquiv`, `xi_L16_zero_mem_iff`, `autL16ZeroMulEquiv` | `DimTwo.lean` |
| Section 6 concluding remark ($L_{10}(r_1) \not\cong L_{10}(r_2)$ with $\operatorname{Aut}(L_{10}(r_1)) \cong \operatorname{Aut}(L_{10}(r_2))$) | `not_leibnizEquiv_L10_of_ne`, `aut_does_not_determine_isomorphism_type` | `NonNilpotentDimOne.lean`, `Summary.lean` |
