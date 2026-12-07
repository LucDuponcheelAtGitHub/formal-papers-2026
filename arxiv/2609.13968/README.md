# A Novel Approach to Counterexamples of the Polujan–Pott Conjecture via Set-Partition Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition Permutations*
- **Author(s)**: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun
- **Copyright**: Copyright © 2026 Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13968 (`arXiv:2609.13968v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory contains a complete Lean 4 formalization of `arXiv:2609.13968v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero conditional assumptions.

The paper investigates a conjecture of Polujan and Pott (Open Problem V.2 of *IEEE Trans. Inf. Theory* 67(2), 2020) stating that for $n \ge 3$, the translation design $\mathrm{Dev}(D_f)$ of a bent function $f$ in $2n$ variables has a $2$-transitive automorphism group if and only if $f$ is extended-affine (EA) equivalent to a canonical Maiorana–McFarland bent function of the form $x \cdot y + g(y)$ with $\deg(g) \le 3$:

1. **Sufficiency holds (`Theorem 1.5`)**: Every Boolean function $f$ on $\mathbb{F}_2^{2n}$ that is EA-equivalent to $x \cdot y + g(y)$ with $\deg(g) \le 3$ yields a translation design $\mathrm{Dev}(D_f)$ isomorphic to a classical symplectic design $S^\pm(2n)$, whose full automorphism group acts $2$-transitively on $\mathbb{F}_2^{2n}$.
2. **Necessity fails (`Theorem 1.6`)**: For every integer $t \ge 2$ and $N = 2^t - 1$, the minimal commutative square-zero $\mathbb{F}_2$-algebra $I_t = \langle u_1, \dots, u_t \rangle \subset \mathbb{F}_2[u_1, \dots, u_t]/\langle u_1^2, \dots, u_t^2 \rangle$ of nilpotency index $t + 1$ induces a triangular set-partition permutation $P_t : \mathbb{F}_2^N \to \mathbb{F}_2^N$ and a Maiorana–McFarland bent function $f_t(x, z) = z \cdot P_t(x)$ in $2N$ variables such that:
   - $f_t$ is a Maiorana–McFarland bent function in $2(2^t - 1)$ variables;
   - the algebraic degree of $f_t$ is $\deg(f_t) = t + 1$; and
   - an explicit nonlinear group isomorphism $\Phi_t : (\mathbb{F}_2^{2N}, +) \to (I_t \oplus I_t^*, \circ)$ pulls back the canonical quadratic form $q(r, \alpha) = \alpha(r)$ to $f_t$ ($q \circ \Phi_t = f_t$) and induces a design isomorphism $\mathrm{Dev}(D_{f_t}) \cong S^\pm(2N)$.

   For all $t \ge 3$, $\deg(f_t) = t + 1 \ge 4$, whereas any Boolean function EA-equivalent to $x \cdot y + g(y)$ with $\deg(g) \le 3$ has algebraic degree at most $3$. Thus $\{f_t\}_{t \ge 3}$ forms an explicit infinite family of counterexamples to the necessity direction of the Polujan–Pott conjecture.

## Section-to-Module Mapping

| Source Section (`proof_.tex`) | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section I & Section II-A: Maiorana–McFarland class, design automorphisms, $2$-transitive actions, EA-equivalence, ANF and algebraic degree, Walsh–Hadamard transform, bent functions, duals, Dillon's theorem | `Papers/arxiv_2609_13968/Preliminaries.lean` | `maioranaMcFarland`, `canonicalMM`, `IsMaioranaMcFarland`, `instMulActionAut`, `IsBlockSetAut`, `blockSetAutSubgroup`, `autEquivBlockSetAut`, `IsTwoTransitiveAction`, `algDegree`, `IsEAEquivalent`, `isEAEquivalent_iff_matrix`, `IsEAEquivalent.algDegree_le_iff`, `walshHadamard`, `IsBentAt`, `IsProdBent`, `bentDual`, `existsUnique_dual_of_isBentAt`, `isProdBent_maioranaMcFarland` |
| Section II-B, Section II-C & Section III: Translation designs, symplectic vector spaces, Lemma II.1, Conjecture I.4, Lemma III.1, Proposition III.2, Theorem I.5 | `Papers/arxiv_2609_13968/TranslationDesigns.lean` | `supportSet`, `translationDesignBlocks`, `TranslationDesignAut`, `image_translationDesignBlocks_eq_differenceSetDevelopment`, `IsSymplecticForm`, `SymplecticIso`, `IsNondegenerateQuadForm`, `stdQuadForm`, `stdSymplecticForm`, `isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm`, `translationDesignIso_canonicalMM_add_var`, `translationDesignIso_canonicalMM_add_mul_pair`, `translationDesignIso_canonicalMM_add_mul_triple`, `translationDesignIso_canonicalMM_of_algDegree_le_three`, `PolujanPottConjecture`, `polujanPottSufficiency` |
| Section IV-A: Truncated polynomial ring $R_t$, maximal square-zero ideal $I_t$, Proposition IV.1, Theorem IV.2 | `Papers/arxiv_2609_13968/SquareZeroAlgebra.lean` | `squareIdeal`, `TruncatedPolyRing`, `genU`, `maximalSquareZeroIdeal`, `SquareZeroIdeal`, `NonemptySubsets`, `monomialBasisElem`, `idealBasisElem`, `squareZeroIdealBasis`, `finrank_squareZeroIdeal`, `instIsLocalRingTruncatedPolyRing`, `maximalIdeal_truncatedPolyRing`, `idealBasisElem_mul`, `ideal_mul_self_eq_zero`, `nilpotencyIndex_maximalSquareZeroIdeal`, `finrank_ge_of_squareZero`, `minimalSquareZeroEquiv`, `finrank_eq_iff_nonempty_nonUnitalAlgEquiv` |
| Section IV-B & Section IV-D(1)–(2): Set partitions $\Pi(S)$, polynomials $P_S$, permutation $P_t$, Definition IV.3, Example IV.4 ($t = 3$), bijectivity of $P_t$, M-M bentness of $f_t$, exact degree $\deg(f_t) = t + 1$ | `Papers/arxiv_2609_13968/SetPartitionPermutations.lean` | `IsSetPartition`, `setPartitions`, `setPartitionPoly`, `setPartitionPerm`, `setPartitionBentFun`, `setPartitionPerm_bijective`, `isMaioranaMcFarland_setPartitionBentFun`, `isProdBent_setPartitionBentFun`, `isBentAt_setPartitionBentFun`, `coordToIdeal`, `one_add_coe_coordToIdeal`, `coordToIdeal_add`, `algDegree_setPartitionBentFun`, `card_setPartitions_univ_three`, `algDegree_setPartitionBentFun_three` |
| Section IV-C & Section IV-D(3): Dual space $I_t^*$, circle group $(I_t \oplus I_t^*, \circ)$, Proposition IV.5, canonical quadratic form $q$, Definition IV.6 ($\Phi_t$), Theorem IV.7, Theorem IV.8, Theorem I.6, disproof of Conjecture I.4 necessity | `Papers/arxiv_2609_13968/SymplecticIsomorphism.lean` | `SquareZeroDual`, `idealDualBasisElem`, `coordToDual`, `TrivialExt`, `idealActDual`, `trivialExtMul`, `trivialExtMul_self_eq_zero`, `circleOp`, `CircleGroup`, `instAddCommGroupCircleGroup`, `card_circleGroup`, `canonicalQuadForm`, `canonicalPolarBilinForm`, `isSymplecticForm_canonicalPolarBilinForm`, `coordTransform`, `coordTransformAddEquiv`, `canonicalQuadForm_coordTransform`, `canonicalQuadForm_circleOp_eq_add`, `setPartitionTranslationDesignIsoStd`, `main_theorem_setPartitionBent`, `not_polujanPottNecessity`, `not_polujanPottConjecture` |
