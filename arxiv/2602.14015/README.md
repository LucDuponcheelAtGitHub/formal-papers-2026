# On the Zero-Classes of Monoid Semi-Congruences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the zero-classes of monoid semi-congruences* (`arXiv:2602.14015`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the zero-classes of monoid semi-congruences*
- **Author(s)**: M. Hoefnagel, N. Martins-Ferreira, M. Sobral
- **Copyright**: Copyright © 2026 M. Hoefnagel, N. Martins-Ferreira, M. Sobral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14015 (`arXiv:2602.14015v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: local source metadata records `arXiv:2602.14015` without an explicit `vN` version suffix.)*

## Formalization Notes

Three minor statement discrepancies were encountered when formalizing the compiled source `main.tex` (`arXiv:2602.14015`) in Lean 4; all have verified counterexamples and sharp repaired formulations in `Papers/arxiv_2602_14015/`:

1. **Missing `1 ∈ M` condition in Proposition 1(5) (`main.tex:97–110`, `arXiv:2602.14015`)**:
   Proposition 1 is stated for an arbitrary subset $M \subseteq A$, and item (5) asserts that $R_M$ is an internal relation in the category of monoids if and only if $R_M$ is closed under componentwise multiplication. In `Monoid` / `MonCat`, an internal relation $R \subseteq A \times A$ must be a submonoid of $A \times A$, which requires $(1, 1) \in R_M$ (equivalently, $1 \in M$) in addition to multiplication compatibility. On $A = (\mathbb{N}, +, 0)$ (`Multiplicative ℕ`) with $M = \{n \in \mathbb{N} \mid n \ge 1\}$ (`Papers.arxiv_2602_14015.nonZeroNatSet` in [`Witnesses.lean`](Papers/arxiv_2602_14015/Witnesses.lean)), `mRel nonZeroNatSet` is multiplication-compatible (`Papers.arxiv_2602_14015.isMulCompatible_mRel_nonZeroNatSet_not_internal`) yet $(0, 0) \notin R_M$, refuting the unguarded equivalence in `MonCat` (`Papers.arxiv_2602_14015.not_prop1_item5_monCat_nonZeroNatSet`). The sharp repaired characterizations in [`SyntacticRelations.lean`](Papers/arxiv_2602_14015/SyntacticRelations.lean) (`Papers.arxiv_2602_14015.isMonoidInternalRel_mRel_iff` and `Papers.arxiv_2602_14015.isRealizedInMonCat_mRel_iff`) include `1 ∈ M` (which holds automatically for all downstream submonoid results).
2. **Converse of Proposition 2(3) and Example 2 (`main.tex:213–227, 287`, `arXiv:2602.14015`)**:
   The prose preceding Example 2 states that $[1]_{R_M} \neq M$ forces $R_M$ not to be a semi-congruence, and concludes in Example 2 ($A = \mathrm{Set}(\mathbb{N}, \mathbb{N})$ modeled by `Function.End ℕ+`, $M = \{u^n \mid n \in \mathbb{N}_0\}$ with $u(x) = 2x$, `Papers.arxiv_2602_14015.doublingSubmonoid`) and Section 4 (`main.tex:287`) that $R_M$ is not a semi-congruence. In fact, Proposition 2(3) is a one-way implication: $[1]_{R_M} \neq M$ only prevents $R_M$ from being a semi-congruence *with zero-class $M$* (for example, any non-normal subgroup such as `Papers.arxiv_2602_14015.s3SwapSubgroup` in $S_3$ has $R_M$ a congruence with strictly smaller zero-class, `Papers.arxiv_2602_14015.not_conditionR_s3SwapSubgroup`). In Example 2 itself, `Papers.arxiv_2602_14015.zeroClass_mRel_doublingSubmonoid_eq` confirms $[1]_{R_M} = \{1\} \neq M$ (so Example 2 witnesses $\mathcal{C}_0 \neq \mathcal{C}$ and $\mathcal{C}_1 \neq \mathcal{C}_0$), while `Papers.arxiv_2602_14015.mRel_doublingSubmonoid_iff` characterizes $a\, R_M\, b \iff \mathrm{range}(a)\text{ is finite} \vee a = b$, showing that $R_M$ **is** a semi-congruence (`Papers.arxiv_2602_14015.isSemiCongruence_mRel_doublingSubmonoid`). The strict inclusion $\mathcal{C}_1 \neq \mathcal{C}$ (`main.tex:287`) holds via Example 1 (`Papers.arxiv_2602_14015.propC1_ne_top`).
3. **Left/right asymmetry and relation identification for $\mathcal{D}_h$ (`main.tex:376–379`, `arXiv:2602.14015`)**:
   Section 4 defines $\mathcal{D}_h$ as the full subcategory of $\mathcal{D}_r$ (or $\mathcal{D}_l$) where $M$ is a group and states that these are the preordered monoids for which the preorder defined by $M$ is a congruence (also writing additive `0 = vu` for multiplicative `1 = vu` on line 378). Requiring $M$ to be a group does not equate the right-homogeneous subcategory $\mathcal{D}_{h,r}$ (`Papers.arxiv_2602_14015.propDhr`) with the left-homogeneous subcategory $\mathcal{D}_{h,l}$ (`Papers.arxiv_2602_14015.propDhl`), and the preorder that becomes a congruence is the one-sided divisibility preorder $\le_r$ (`rightDivPreorder` on $\mathcal{D}_{h,r}$, `Papers.arxiv_2602_14015.propDhr_iff_rightDivPreorder_congruence`) or $\le_l$ (`leftDivPreorder` on $\mathcal{D}_{h,l}$, `Papers.arxiv_2602_14015.propDhl_iff_leftDivPreorder_congruence`) rather than Pin's syntactic preorder $\le_M$. On the dyadic affine monoid $\mathbb{Z} \rtimes_2 \mathbb{N}$ (`Papers.arxiv_2602_14015.DyadicAffine`) with $M = \mathbb{Z} \times \{0\}$ (`Papers.arxiv_2602_14015.dyadicBaseSubgroup`), $(A, M) \in \mathcal{D}_{h,r} \setminus \mathcal{D}_{h,l}$ and $\le_M$ is not symmetric (`Papers.arxiv_2602_14015.dyadicBaseSubgroup_separates_Dh`), while $(A^{\mathrm{op}}, M^{\mathrm{op}}) \in \mathcal{D}_{h,l} \setminus \mathcal{D}_{h,r}$, proving $\mathcal{D}_{h,r} \neq \mathcal{D}_{h,l}$ and $\mathcal{D}_r \neq \mathcal{D}_l$ (`Papers.arxiv_2602_14015.dyadicAffine_separates_Dhr_Dhl_and_C50`).

## Scope & Summary

Every formalizable definition, proposition, example, subcategory inclusion, strictness separation, and categorical equivalence in `main.tex` (Sections 2–4) is formalized inside `namespace Papers.arxiv_2602_14015` under standard Lean axioms:

- **Section 2 (`Defs.lean`, `SyntacticRelations.lean`)**:
  - Eilenberg's $M$-congruence (`syntacticRel`, `syntacticCon`), Pin's $M$-preorder (`syntacticPreorderRel`), the $M$-relation (`mRel`), and zero-classes (`zeroClass`).
  - Internal relations, semi-congruences, internal preorders, and internal equivalences in `Monoid` and `MonCat` (`IsMonoidInternalRel`, `IsMonCatInternalRel`, `IsRealizedInMonCat`, `IsSemiCongruence`, `IsInternalPreorder`, `IsInternalEquivalence`).
  - **Proposition 1(1)–(5)** (both monoid and categorical `MonCat` forms, including the sharp repaired statement of Proposition 1(5) requiring `1 ∈ M` and the categorical counterexample `not_prop1_item5_monCat_nonZeroNatSet`) and **Proposition 2(1)–(6)**.
- **Section 3 (`SyntacticRelations.lean`, `Examples.lean`)**:
  - **Proposition 3**: equivalence between `M = [1]_{R_M}` and condition `(R)`, and clot characterization when `R_M` is internal.
  - **Example 1** (`evenBicyclicSubmonoid` in `Semigroup.BicyclicMonoid` and its canonical presentation `PresentedBicyclic` with unique normal form `bicyclic_existsUnique_normalForm`): explicit proof that `R_M` fails multiplication compatibility (`not_evenBicyclic_rel_qp_q2p2`, `not_isSemiCongruence_mRel_evenBicyclic`) and is not a semi-congruence.
  - **Example 2** (`doublingSubmonoid` in `Function.End ℕ+`): proof that `[1]_{R_M} = {1} ≠ M`, together with the full characterization `mRel M a b ↔ (Set.range a).Finite ∨ a = b` showing `R_M` is nonetheless a semi-congruence.
  - Trivial submonoids (`⊥`, `⊤`), condition `(*)` (`ConditionStar`), Dedekind-finite monoids (`IsDedekindFiniteMonoid`), Examples `I(i)` and `I(ii)`, and **Remark 1** (normal subgroups, coset congruences, conjugation-closed submonoids, and preordered groups).
- **Section 4 (`Subcategories.lean`, `Equivalences.lean`, `Separations.lean`, `Witnesses.lean`)**:
  - Full subcategories `𝒞₀, …, 𝒞₅`, `𝒞_{0.5}`, `𝒞_{(i,0)}`, `𝒟`, `𝒟_r`, `𝒟_l`, `𝒟_{h,r}`, `𝒟_{h,l}` of `SubmonoidPair` (`𝒞`).
  - Syntactic clot word characterization (`isClot_iff_clotWordCondition`) and implication `ClotWordCondition.conditionR`.
  - Categorical equivalences `𝒞_{(4,0)} ≌ PreorderedGroupCat` (`equivC40PreorderedGroupCat`) and `𝒞_{(5,0)} ≌ GroupConCat` (`equivC50GroupConCat`), plus non-equivalence of the positive-cone functor `PreorderedMonoidCat ⥤ 𝒟` (`not_isEquivalence_posConeFunctor`).
  - **Example 3** (`permEndSubmonoid` in `Function.End X`), internal-preorder and congruence characterizations of `𝒟`, `𝒟_r`, `𝒟_l`, `𝒟_{h,r}`, `𝒟_{h,l}` (`propD_iff_forall_mul_mem`, `IsInternalPreorder.le_syntacticPreorderRel`, `propDr_rightDivPreorder_le_syntacticPreorderRel`, `propDl_leftDivPreorder_le_syntacticPreorderRel`), and strictness (`≠`) of all strict inclusions in the Section 4 diagram (including the left/right separation of `𝒟_{h,r}` and `𝒟_{h,l}` on `DyadicAffine`).

## Module Guide

- [`Papers/arxiv_2602_14015.lean`](Papers/arxiv_2602_14015/): root umbrella exporting all modules.
- [`Defs.lean`](Papers/arxiv_2602_14015/Defs.lean): core definitions, internal relation predicates, submonoid properties, and `SubmonoidPair`.
- [`SyntacticRelations.lean`](Papers/arxiv_2602_14015/SyntacticRelations.lean): Propositions 1–3, Remark 1, condition `(*)`, Dedekind finiteness, and `MonCat` bridges.
- [`Examples.lean`](Papers/arxiv_2602_14015/Examples.lean): bicyclic presentation isomorphism and normal form, Example 1, Example 2, Examples I(i)–I(ii), and $S_3$ counterexample.
- [`Witnesses.lean`](Papers/arxiv_2602_14015/Witnesses.lean): `MonFin3Zero`, Example 3 (`permEndSubmonoid`), additive witnesses (`nonZeroNatSet`, `nonnegIntSubmonoid`), and `DyadicAffine`.
- [`Subcategories.lean`](Papers/arxiv_2602_14015/Subcategories.lean): Section 4 subcategories, clot word characterization, diagram inclusions, and `𝒟`/`𝒟_r`/`𝒟_l`/`𝒟_{h,r}`/`𝒟_{h,l}` characterizations.
- [`Equivalences.lean`](Papers/arxiv_2602_14015/Equivalences.lean): `PreorderedMonoidCat`, `PreorderedGroupCat`, `GroupConCat`, equivalences for `𝒞_{(4,0)}` and `𝒞_{(5,0)}`, and `posConeFunctor`.
- [`Separations.lean`](Papers/arxiv_2602_14015/Separations.lean): strictness (`≠`) of every strict subcategory inclusion in Section 4.
