# Non-Induced Representations in Characteristic Zero (`arXiv:2610.33086`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Sean Dimmock, *Non-Induced Representations in Characteristic Zero*
(`arXiv:2610.33086`). Every definition, proposition, lemma, theorem, corollary, and worked example
in the paper is formalized inside `namespace Papers.arxiv_2610_33086` and verified solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Formalization Notes

All theorem, proposition, lemma, and corollary statements in Sean Dimmock, *Non-Induced
Representations in Characteristic Zero* (`arXiv:2610.33086`), hold mathematically (subject to the
standard `n ≥ 2` convention for dihedral groups noted below) and are formalized under standard Lean
axioms without `sorry`. Two minor local points in Section 4 were clarified during formalization:

1. **Section 4.1, alternative proof of Theorem 17 (`main.tex:418-420`)**:
   In the alternative symmetric-group argument (`main.tex:411-429`), the paper notes that for every
   partition `λ ≠ (n)` of `n`, the Young permutation module `M^λ = Ind_{S_λ}^{S_n} 1` vanishes in
   `Q_k(S_n)` and decomposes as `M^λ = ∑_{μ ⊢ n} K_{μ,λ} S^μ` with `(K_{μ,λ})` unitriangular under
   the dominance order, and then claims that induction on dominance yields `[S^λ] = 0` for every
   `λ ≠ (n)`. Because the trivial partition `(n)` is the maximum element in dominance order and
   `K_{(n),λ} = 1` for every `λ ⊢ n`, the `p(n) - 1` homogeneous linear equations
   `∑_{μ ⊵ λ} K_{μ,λ} [S^μ] = 0` (`λ ≠ (n)`) in the `p(n)` classes `[S^μ]` leave a one-dimensional
   solution space over `ℤ`: for example, when `n = 3`, `(x_{(3)}, x_{(2,1)}, x_{(1,1,1)}) = (1, -1, 1)`
   satisfies both `x_{(3)} + x_{(2,1)} = 0` (`λ = (2,1)`) and
   `x_{(3)} + 2 x_{(2,1)} + x_{(1,1,1)} = 0` (`λ = (1,1,1)`) with `x_{(2,1)} ≠ 0`. Thus the
   vanishing of `M^λ` (`λ ≠ (n)`) alone expresses each `[S^λ]` as an integer multiple of `[1]` (in
   particular `[1] + [S^{(n-1,1)}] = 0`, formalized as
   `Papers.arxiv_2610_33086.nonInducedMk_one_add_specht_singletonSecondRow_eq_zero`) rather than
   forcing `[S^λ] = 0` without inducing a non-trivial character from a proper subgroup. Theorem 17
   itself (`Q_k(S_n) = 0` for all `n ≥ 3`) is completely unaffected and is proved unconditionally
   via the paper's primary proof (`Z(S_n) = {e}`, `S_n` is not a `p`-group for `n ≥ 3`, and
   Theorem 16) in `Papers.arxiv_2610_33086.nonInducedRepRing_perm_subsingleton` and
   `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_perm_subsingleton`.

2. **Section 4.2, Theorem 18 (`main.tex:444-453`)**:
   In Theorem 18, `D_{2n}` denotes the dihedral group of order `2n` (`DihedralGroup n` in Mathlib).
   Following standard group-theoretic convention, `n ≥ 2` is required: in Mathlib `DihedralGroup 0`
   is the infinite dihedral group `ℤ ⋊ C_2`, while for the degenerate case `n = 1 = 2^0`,
   `DihedralGroup 1 ≃* C_2` is cyclic of order `2`, so `D_2 / D_2' ≃* C_2` (not `C_2 × C_2`), the
   reflection subgroup `⟨s⟩` equals the whole group `D_2` (not a proper subgroup), and Theorem 3
   gives `Q_k(D_2) ≃+* ℤ` rather than `𝔽_2`. For all `n ≥ 2`, both proofs in Section 4.2 go through
   verbatim and are formalized in `Papers.arxiv_2610_33086.nonInducedRepRing_dihedral_pow_two`,
   `Papers.arxiv_2610_33086.nonInducedRepRing_dihedral_of_not_pow_two`,
   `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_dihedral_pow_two`, and
   `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two`.

## Source & Attribution

- **Title**: *Non-Induced Representations in Characteristic Zero*
- **Author(s)**: Sean Dimmock
- **Copyright**: Copyright © 2026 Sean Dimmock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33086 (`arXiv:2610.33086v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a finite group $G$ over a field $k$, let $R_k(G)$ denote the split Grothendieck ring (Green
ring) of finite-dimensional $kG$-modules (`TauCeti.repRing k G`), and let
$$I(G) := \sum_{H < G} \operatorname{Ind}_H^G R_k(H)$$
be the full induced ideal generated by induction from all proper subgroups $H < G$. The **ring of
non-induced representations**
$$Q_k(G) := R_k(G) / I(G)$$
measures the failure of virtual representations induced from proper subgroups to generate $R_k(G)$.

Working over an algebraically closed field $k$ of characteristic $0$ (along with the coprime
modular cyclic case of Jolliffe–Spencer in Corollary 4), the paper completely determines the ring
structure of $Q_k(G)$ for every finite group $G$:

1. **Cyclic groups (§2.1)**: For $G \cong C_n$ over an algebraically closed field $k$ with
   $\operatorname{char}(k) = 0$ (Theorem 3) or $\operatorname{char}(k) = p \nmid n$ (Corollary 4),
   $Q_k(C_n) \cong \mathbb{Z}[X] / (\Phi_n(X))$, a free $\mathbb{Z}$-module of rank $\varphi(n)$.
2. **Finite abelian groups (§2.2)**: If $G$ has a non-cyclic $p$-primary component, $p Q_k(G) = 0$
   (Lemma 5), so $Q_k(G) = 0$ whenever $G$ has non-cyclic primary components at two distinct primes.
   For a non-cyclic abelian $p$-group $G \cong \prod_{i=1}^r C_{p^{a_i}}$ ($r > 1$, $a_i > 0$),
   Proposition 6, Lemma 7, Proposition 8, and Lemma 9 establish
   $$Q_k(G) \cong \frac{\mathbb{F}_p[u_1, \dots, u_r]}{(u_1^{p^{a_1 - 1}}, \dots, u_r^{p^{a_r - 1}})^{p - 1}}, \qquad \dim_{\mathbb{F}_p} Q_k(G) = p^{\sum_{i=1}^r a_i - r} \binom{p + r - 2}{r}.$$
   Combining this with $Q_k(G \times H) \cong Q_k(G) \otimes_{\mathbb{Z}} Q_k(H)$ for coprime
   $|G|, |H|$ (Lemma 10) yields the three-way classification of $Q_k(G)$ for all finite abelian
   groups (Theorem 11).
3. **General finite groups (§3)**: For any finite $p$-group $P$, monomiality (Lemma 12) implies that
   $Q_k(P)$ is generated by linear characters (Corollary 13), and linear-character projection shows
   that inflation induces an isomorphism $Q_k(P) \cong Q_k(P / P')$ (Lemma 14 and Corollary 15).
   Together with Brauer's induction theorem, this classifies $Q_k(G)$ for every finite group $G$
   (Theorem 16) and proves $Q_k(G) \neq 0 \iff G \text{ is elementary}$.
4. **Symmetric and dihedral groups (§4)**: Specializing and reproving directly via explicit
   representation theory gives $Q_k(S_n) = 0$ for all $n \ge 3$ (Theorem 17) and, for $n \ge 2$,
   $Q_k(D_{2n}) \cong \mathbb{F}_2$ if $n$ is a power of $2$ and $Q_k(D_{2n}) = 0$ otherwise
   (Theorem 18). See `## Formalization Notes` for two minor local clarifications in Section 4.

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Definition 1 (Elementary group) | `main.tex:67-69` | `Papers.arxiv_2610_33086.IsElementaryGroup`, `Papers.arxiv_2610_33086.isElementaryGroup_iff_exists_mulEquiv_prod` | `Defs.lean` |
| Definition 2 ($I_H$, $I(G)$, $Q_k(G)$) | `main.tex:73-81` | `Papers.arxiv_2610_33086.inducedIdeal`, `Papers.arxiv_2610_33086.fullInducedIdeal`, `Papers.arxiv_2610_33086.nonInducedRepRing` | `Defs.lean` |
| Brauer–Green Criterion ($Q_k(G) \neq 0 \iff G$ elementary) | `main.tex:85` | `Papers.arxiv_2610_33086.nontrivial_nonInducedRepRing_iff_isElementaryGroup`, `Papers.arxiv_2610_33086.subsingleton_nonInducedRepRing_iff_not_isElementaryGroup` | `GeneralGroup.lean` |
| Theorem 3 ($Q_k(C_n)$ in $\operatorname{char}(k) = 0$) | `main.tex:98-102` | `Papers.arxiv_2610_33086.nonInducedRepRing_cyclic_charZero`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_cyclic_charZero` | `Cyclic.lean` |
| Corollary 4 ($Q_k(C_n)$ in $\operatorname{char}(k) = p \nmid n$) | `main.tex:105-109` | `Papers.arxiv_2610_33086.nonInducedRepRing_cyclic_charP`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_cyclic_charP` | `Cyclic.lean` |
| Finite Abelian Primary Trichotomy | `main.tex:119-123` | `Papers.arxiv_2610_33086.abelian_primary_trichotomy` | `CoprimeProduct.lean` |
| Lemma 5 ($\mathbb{F}_p$-algebra structure on $Q_k(G)$) | `main.tex:125-161` | `Papers.arxiv_2610_33086.nsmul_prime_nonInducedRepRing_eq_zero`, `Papers.arxiv_2610_33086.natCast_prime_nonInducedRepRing_eq_zero`, `Papers.arxiv_2610_33086.zmodAlgebraOfNonCyclicPPrimary` | `AbelianTorsion.lean` |
| Two-Prime Vanishing Corollary | `main.tex:163-164` | `Papers.arxiv_2610_33086.nonInducedRepRing_subsingleton_of_two_nonCyclicPPrimary` | `AbelianTorsion.lean` |
| Equation (1) & Subgroup-Sum Ideal | `main.tex:172-186` | `Papers.arxiv_2610_33086.abelianRepRingEquivMonoidAlgebra_symm_repRingInd_linearChar`, `Papers.arxiv_2610_33086.comap_fullInducedIdeal_eq_span_subgroupSum` | `Defs.lean` |
| Proposition 6 ($\mathbb{F}_p[\hat{G}] / I_p(G)$ presentation) | `main.tex:189-192` | `Papers.arxiv_2610_33086.modPInducedIdeal_eq_orderPSubgroupSumIdeal`, `Papers.arxiv_2610_33086.nonInducedRepRing_abelianPGroup_equiv_modP` | `AbelianTorsion.lean` |
| Lemma 7 ($I_p(G) = \iota(I_p(B))$) | `main.tex:199-214` | `Papers.arxiv_2610_33086.modPInducedIdeal_eq_map_pTorsion` | `AbelianTorsion.lean` |
| Proposition 8 (Elementary abelian $C_p^r$) | `main.tex:220-269` | `Papers.arxiv_2610_33086.nonInducedRepRing_elementaryAbelian_algEquiv`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_elementaryAbelian_eq_sum`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_elementaryAbelian` | `AbelianPresentation.lean` |
| Example 1 ($Q_k(C_3 \times C_3)$) | `main.tex:270-273` | `Papers.arxiv_2610_33086.nonInducedRepRing_c3_sq_algEquiv`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_c3_sq`, `Papers.arxiv_2610_33086.shifted_linearChar_relations_c3_sq` | `AbelianPresentation.lean` |
| Lemma 9 (General non-cyclic abelian $p$-groups) | `main.tex:277-295` | `Papers.arxiv_2610_33086.nonInducedRepRing_abelianPGroup_algEquiv`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_abelianPGroup` | `AbelianPresentation.lean` |
| Lemma 10 ($Q_k(G \times H) \cong Q_k(G) \otimes_{\mathbb{Z}} Q_k(H)$) | `main.tex:297-309` | `Papers.arxiv_2610_33086.coprime_subgroup_eq_prod`, `Papers.arxiv_2610_33086.repRingProdEquiv`, `Papers.arxiv_2610_33086.nonInducedRepRing_prod_equiv` | `CoprimeProduct.lean` |
| Theorem 11(1)–(3) (Finite abelian classification) | `main.tex:311-324` | `Papers.arxiv_2610_33086.nonInducedRepRing_abelian_cyclic`, `Papers.arxiv_2610_33086.nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_abelian_uniqueNonCyclic`, `Papers.arxiv_2610_33086.nonInducedRepRing_abelian_twoNonCyclic` | `CoprimeProduct.lean` |
| Lemma 12 (Monomiality of $p$-groups) | `main.tex:330-332` | `Papers.arxiv_2610_33086.exists_proper_indFDRep_ofLinearCharacter_of_isPGroup` | `GeneralGroup.lean` |
| Corollary 13 (Linear generation of $Q_k(P)$) | `main.tex:334-336` | `Papers.arxiv_2610_33086.nonInducedRepRing_pGroup_eq_closure_linearChar`, `Papers.arxiv_2610_33086.nonInducedRepRing_pGroup_subring_closure_linearChar`, `Papers.arxiv_2610_33086.nonInducedAbelianizationHom_surjective` | `GeneralGroup.lean` |
| Lemma 14 ($\ker \Psi = I(P / P')$) | `main.tex:346-381` | `Papers.arxiv_2610_33086.ker_nonInducedAbelianizationHom` | `GeneralGroup.lean` |
| Corollary 15 ($Q_k(P) \cong Q_k(P / P')$) | `main.tex:382-387` | `Papers.arxiv_2610_33086.nonInducedRepRing_pGroup_equiv_abelianization` | `GeneralGroup.lean` |
| Theorem 16 (General finite group classification) | `main.tex:389-397` | `Papers.arxiv_2610_33086.nonInducedRepRing_subsingleton_of_not_isElementaryGroup`, `Papers.arxiv_2610_33086.nonInducedRepRing_general_cyclic`, `Papers.arxiv_2610_33086.nonInducedRepRing_elementary_nonCyclic_ringEquiv`, `Papers.arxiv_2610_33086.nonInducedRepRing_elementary_nonCyclic_algEquiv`, `Papers.arxiv_2610_33086.finrank_nonInducedRepRing_elementary_nonCyclic` | `GeneralGroup.lean` |
| Theorem 17 ($Q_k(S_n) = 0$ for $n \ge 3$) | `main.tex:404-429` | `Papers.arxiv_2610_33086.nonInducedRepRing_perm_subsingleton`, `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_perm_subsingleton`, `Papers.arxiv_2610_33086.nonInducedMk_permutationModule_eq_zero`, `Papers.arxiv_2610_33086.permutationModule_eq_sum_kostkaNumber_smul_specht`, `Papers.arxiv_2610_33086.nonInducedMk_one_add_specht_singletonSecondRow_eq_zero` | `SymmetricDihedral.lean` |
| Theorem 18 ($Q_k(D_{2n})$ for $n \ge 2$) | `main.tex:450-517` | `Papers.arxiv_2610_33086.nonInducedRepRing_dihedral_pow_two`, `Papers.arxiv_2610_33086.nonInducedRepRing_dihedral_of_not_pow_two`, `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_dihedral_pow_two`, `Papers.arxiv_2610_33086.nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two`, `Papers.arxiv_2610_33086.nonInducedModTwoDimEquiv` | `SymmetricDihedral.lean` |
