# On the Automorphisms of the Power Semigroups of a Numerical Semigroup (`arXiv:2604.26901`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Salvatore Tringali and Kerou Wen, *On the automorphisms of the power semigroups of a numerical semigroup* (`arXiv:2604.26901`, *Transactions of the London Mathematical Society* 13 (2026), No. 1, Art. ID e70030, 11 pp).

## Source & Attribution

- **Title**: *On the automorphisms of the power semigroups of a numerical semigroup*
- **Author(s)**: Salvatore Tringali, Kerou Wen
- **Copyright**: Copyright © 2026 Salvatore Tringali, Kerou Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26901 (`arXiv:2604.26901v1`); DOI: https://doi.org/10.1112/tlm3.70030; Transactions of the London Mathematical Society 13 (2026), No. 1, Art. ID e70030, 11 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary lemmas, propositions, claims, main theorems, and future-research conjectures from Sections 1–5 of `arXiv:2604.26901` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Definitions & Frobenius Number)**: numerical semigroups (`IsNumericalSemigroup`), numerical monoids (`AddSubmonoid.IsNumericalSemigroup`), zero-adjunction (`adjoinZero`), conductor (`numericalConductor`), Frobenius number (`numericalFrobenius` as greatest element of $\mathbb{Z} \setminus H$), and non-degenerate benchmark examples $\langle 2, 3 \rangle$ (`twoThreeNumericalMonoid`) and $\{2\} \cup \mathbb{N}_{\ge 4}$ (`evenAndAtLeastFour`).
- **Section 2 (Preliminary Results)**: finiteness of solutions to $X A = B$ (`PowerSemigroup.finite_setOf_mul_eq`), exponential lower bound $2^{|A|-1}$ for $X A = A^n$ (`n > 2`, `ReducedPowerMonoid.two_pow_ncard_sub_one_le_ncard_mul_eq_pow` and cardinal version `two_pow_mk_sdiff_one_le_mk_mul_eq_pow`), finitary restriction for reduced power monoid isomorphisms (`ReducedPowerMonoid.restrictFinMulEquiv`), linear lower bound $|A|$ for $A^{2n} = A^n X$ (`n > 1`, `PowerSemigroup.ncard_le_ncard_pow_two_mul_eq` and cardinal version `mk_le_mk_pow_two_mul_eq`), finitary restriction for large power semigroup isomorphisms (`PowerSemigroup.restrictFinMulEquiv`), and the idempotent equalizing principle (`PowerSemigroup.eq_of_isIdempotentElem_of_mulAut_pair_eq`).
- **Section 3 (Automorphisms of $\mathcal{P}_0(H)$)**: Nathanson's Fundamental Theorem of Additive Number Theory (`exists_Icc_subset_finsetNsmul_of_gcd_eq_one`) and its scaled interval corollary (`exists_scaled_Icc_subset_finsetNsmul_of_three_le_card`), Tringali–Yan's finitary two-element pair rigidity (`exists_addAut_pair_eq_of_reducedFinAddAut`), Higgins's theorem on the triviality of $\mathrm{Aut}(H)$ (`isNumericalSemigroup_monoid_subsingleton_addAut`), the fixed-point lemma for $\{0, x\}$ (`reducedAddPowerMonoid_addAut_pair_eq_self`), the threshold submonoid membership criterion $y \in X \iff H_y + X = H_y^\ast + X$ (`mem_iff_tailSubmonoid_add_eq`), and **Theorem 3.3** (`subsingleton_addAut_reducedAddPowerMonoid`, triviality of $\mathrm{Aut}(\mathcal{P}_0(H))$ for every numerical monoid $H$).
- **Section 4 (Automorphisms of $\mathcal{P}(H)$)**: singleton rigidity (`addPowerSemigroup_addAut_singleton_eq_self`), minimum preservation $\min f(X) = \min X$ (`sInf_coe_addAut_apply`), the $T$-conjugacy congruence (`AddCon.tConjugacy`), **Claim A** (`tConjugacyQuotientAddEquivReducedNat`: $\mathcal{P}(H)/{\sim_T} \simeq^+ \mathcal{P}_0(\mathbb{N})$), **Claim B** (`tConjugacyQuotientAddAut`: induced quotient automorphism $r_f$), and **Theorem 4.3** (`subsingleton_addAut_addPowerSemigroup`, triviality of $\mathrm{Aut}(\mathcal{P}(H))$ for every numerical semigroup $H$).
- **Section 5 (Prospects for Future Research)**: augmentation embeddings (`PowerSemigroup.mulAutHom`, `AddPowerSemigroup.addAutHom`), inner automorphisms (`IsInnerAut`), canonical isomorphism predicates (`IsCanonicallyIsomorphicAut`), and **Conjectures A and B** (`AddPowerSemigroup.ConjectureA`, `PowerSemigroup.ConjectureB`, `AddPowerSemigroup.ConjectureB`) formulated as named `Prop` definitions and assumed via explicit hypothesis binders in conditional corollaries (`conjectureA_implies_natCard_eq_two`, `conjectureB_implies_restrict_reduced_and_fin`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism` | Sections 1, 5 | `PowerSemigroup.instMonoid`, `PowerSemigroup.mulAutHom`, `PowerSemigroup.IsInnerAut`, `AddPowerSemigroup.ConjectureA`, `PowerSemigroup.ConjectureB` |
| `PaperLib.Algebra.Group.Pointwise.PowerMonoid.FinitaryRestriction` | Section 2 | `PowerSemigroup.finite_setOf_mul_eq`, `ReducedPowerMonoid.restrictFinMulEquiv`, `PowerSemigroup.restrictFinMulEquiv` |
| `PaperLib.Algebra.Group.Pointwise.PowerMonoid.SingletonRigidity` | Sections 2, 4 | `PowerSemigroup.eq_of_isIdempotentElem_of_mulAut_pair_eq`, `PowerSemigroup.isRightRegular_iff_exists_singleton`, `PowerSemigroup.exists_mulEquiv_singleton_apply_eq`, `Con.tConjugacy` |
| `Papers.arxiv_2604_26901.NumericalSemigroup` | Sections 1, 3 | `IsNumericalSemigroup`, `numericalConductor`, `numericalFrobenius`, `isNumericalSemigroup_subsingleton_addAut`, `tailSubmonoid`, `puncturedTailSubmonoid`, `mem_iff_tailSubmonoid_add_eq` |
| `Papers.arxiv_2604_26901.NathansonInterval` | Section 3 | `finsetNsmul`, `exists_bezout_finsetNsmul_of_gcd_eq_one`, `exists_Icc_subset_finsetNsmul_of_gcd_eq_one`, `exists_scaled_Icc_subset_finsetNsmul_of_three_le_card` |
| `Papers.arxiv_2604_26901.FinitaryPairRigidity` | Section 3 | `IsTwoElemZeroSet`, `isTwoElemZeroSet_iff_exists_pair`, `exists_addAut_pair_eq_of_reducedFinAddAut`, `reducedAddPowerMonoid_addAut_pair_eq_self` |
| `Papers.arxiv_2604_26901.MainTheorems` | Sections 2–5 | `subsingleton_addAut_reducedAddPowerMonoid`, `addPowerSemigroup_addAut_singleton_eq_self`, `sInf_coe_addAut_apply`, `tConjugacyQuotientAddEquivReducedNat`, `tConjugacyQuotientAddAut`, `subsingleton_addAut_addPowerSemigroup` |
| `Papers.arxiv_2604_26901` | All | Public re-export of the formalization modules |
