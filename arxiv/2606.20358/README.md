# Formalizing Extended Complex Numbers, Möbius Transformations, and Cross Ratio in Lean 4

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fubin Yan and Kenneth W. Shum, *"Formalizing Extended Complex Numbers, Möbius Transformations, and Cross Ratio in Lean 4"* (`arXiv:2606.20358v3`), proven completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No substantive mathematical divergences from `arXiv:2606.20358v3`. All definitions, constructions, and theorems are formalized faithfully on `EComplex` (`Option ℂ`, identified with `OnePoint ℂ`) and bridged to `GL (Fin 2) ℂ`, `PGL(2, ℂ)`, `PSL(2, ℂ)`, `OnePoint.crossRatio`, and `Equiv.Perm (Fin 4)`.

## Source & Attribution

- **Title**: *Formalizing Extended Complex Numbers, Mobius Transformations, and Cross Ratio in Lean 4*
- **Author(s)**: Fubin Yan, Kenneth W. Shum
- **Copyright**: Copyright © 2026 Fubin Yan, Kenneth W. Shum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20358 (`arXiv:2606.20358v3`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This repository formalizes the definitions, constructions, algebraic structures, and theorems of Sections 1–7 of `arXiv:2606.20358v3` on canonical shared carriers (`OnePoint ℂ`, `GL (Fin 2) ℂ`, `PGL(2, ℂ)`, `PSL(2, ℂ)`, `OnePoint.crossRatio`, and `Equiv.Perm (Fin 4)`), with all paper-specific declarations scoped inside `namespace Papers.arxiv_2606_20358`. Every proof is complete and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| **Section 3**: Extended Complex Numbers $\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$ | `Papers/arxiv_2606_20358/EComplex.lean` | `EComplex` (`abbrev EComplex := Option ℂ`, identified with `OnePoint ℂ`), `EComplex.infty` (`∞`), `add`, `neg`, `sub`, `mul`, `inv`, `div`, `toComplex`, algebraic instances and simplification lemmas |
| **Sections 1, 4.1, 4.2, 6.2**: Linear Fractional Transformations & Elementary Generators | `Papers/arxiv_2606_20358/LinearFracTrans.lean` | `LinearFracTrans`, `det`, `apply`, `FunEq`, `translation`, `dilation`, `rotation`, `inversion`, `apply_sub_apply`, `comp`, `id`, `inv`, `Group LinearFracTrans`, `MulAction LinearFracTrans EComplex`, `toGL : LinearFracTrans ≃* GL (Fin 2) ℂ` |
| **Sections 1, 4.3, 7**: Quotient Group, $\operatorname{PGL}(2,\mathbb{C}) \cong \operatorname{PSL}(2,\mathbb{C})$, and $S_4$ Subgroup | `Papers/arxiv_2606_20358/QuotientAndSubgroups.lean` | `Proportional`, `funEq_iff_proportional`, `lftsetoid`, `quotMul`, `quotInv`, `quotOne`, `Group (Quotient lftsetoid)`, `MulAction (Quotient lftsetoid) EComplex`, `FaithfulSMul`, `quotientEquivPGL`, `pslEquivQuotient`, `s4ToQuotient`, `s4ToQuotient_injective` |
| **Section 5**: Three-Point Mapping & Sharp 3-Transitivity | `Papers/arxiv_2606_20358/ThreePointMapping.lean` | `fixes_three_is_id`, `lft_uniqueness`, `lftInftyFirst`, `lftInftySecond`, `lftInftyThird`, `lftFiniteToZeroOneInfty`, `exist_LFT_to_zero_one_infty`, `exist_LFT_mapping_three_point`, `unique_exist_LFT_mapping_three_point`, `existsUnique_quotient_mapping_three_point` |
| **Section 6**: Cross Ratio, Möbius Invariance & Six-Value $S_4$ Orbit | `Papers/arxiv_2606_20358/CrossRatio.lean` | `cross_ratio`, `cross_ratio_coe`, `cross_ratio_infty_{first,second,third,fourth}`, `cross_ratio_eq_onePoint_crossRatio`, `cross_ratio_ne_zero_one_infty`, `cross_ratio_invariant`, `cross_ratio_swap_12_complement`, `cross_ratio_swap_13_inv`, `cross_ratio_six_values`, `cross_ratio_perm_mem_six` |

## Related formalizations

- **Original Lean formalization (Fubin Yan, Kenneth W. Shum)** — Original Lean formalization described in arXiv:2606.20358; this Lean 4 package is an independent AI-generated formalization from the paper.
