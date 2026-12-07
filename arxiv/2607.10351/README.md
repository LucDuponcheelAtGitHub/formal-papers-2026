# Matrix Generators for the Unit Groups of $L_K(1,d)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Matrix generators for the unit groups of $L_K(1,d)$*
- **Author(s)**: Huynh Viet Khanh, Vo Hoang Thanh
- **Copyright**: Copyright © 2026 Huynh Viet Khanh, Vo Hoang Thanh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10351v1 (`arXiv:2607.10351v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of `arXiv:2607.10351v1` on the canonical
Leavitt path algebra carrier `TauCeti.leavittAlgebra K d` ($L_K(R_d) \cong L_K(1, d)$) and its
unit group `(TauCeti.leavittAlgebra K d)ˣ`. All 29 numbered definitions, lemmas, propositions,
theorems, and corollaries in Sections 2–8 of the paper (together with the simple-expansion
characterization and cardinality formula $1 + r(d - 1)$ for $d$-ary leaf sets, Freeland's
single-leaf-set subgroup identification, and the diagonal subalgebra isomorphism
$\mathcal{D} \cong C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K)$) are formalized with zero `sorry`,
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus one external
`PaperLib` megatheorem axiom `PaperLib.Algebra.KTheory.ara_brustenga_cortinas_exact_seq_k1_k2`
(the Ara–Brustenga–Cortiñas exact sequence computing $K_1(L_K(1, d))$ and $K_2(L_K(1, d))$,
used in `FullUnitGroup.lean` and `FinitePresentability.lean` and recorded under `status.axioms`
in `formalization.yaml`).
In Section 8 (`FinitePresentability.lean`), all genuinely unconditional implications and
equivalences—including the finite-presentability equivalences among $L_K(1, d)^\times$,
$L_K(1, d)^\times / K^\times$, $E_n(L_K(1, d))$ across all admissible ranks, and finite normal
generation of $K_2(n, L_K(1, d))$ in $\mathrm{St}_n(L_K(1, d))$; the sufficiency implications from
finite generation of $K_2(n, L_K(1, d))$ or $\ker(\kappa_n)$ to finite presentability of
$L_K(1, d)^\times$; the universal central extension
$\mathrm{St}_n(R)/[\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ and Schur-multiplier / $H_2$
identifications on $K_2(n, R)/[\mathrm{St}_n(R), K_2(n, R)]$; Proposition 8.3; all of
Corollary 8.4 part 2 (`isFinitelyPresented_units_and_quotient_of_injective_stabilizeUnstableK2`),
together with automatic centrality from injective stabilization
(`isCentralExtension_toElementary_of_injective_stabilizeUnstableK2`); and Corollary 8.5 part 3 plus
the forward direction of Corollary 8.5 part 2—are proved unconditionally. The 11 Section 8
declarations asserting the unquotiented isomorphism $K_2(n, L_K(1, d)) \cong M(E_n(L_K(1, d)))$ or
its necessity/converse consequences in Theorem 8.2, Corollary 8.4 part 1, and Corollary 8.5
parts 1–2 take the explicit centrality hypothesis
`(hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension)` (or
corresponding two-rank / existence centrality hypotheses); see
[Formalization Notes: Explicit Centrality Hypothesis (Section 8)](#formalization-notes-explicit-centrality-hypothesis-section-8).

## Module Map

- `Papers/arxiv_2607_10351/Defs.lean` — Shared paper-level types and canonical `TauCeti` /
  `PaperLib` carrier aliases: `Word`, `CantorSpace`, `cylinder` (`PiNat.wordCylinder`),
  `prependWord` (`PiNat.prependWord`), `dropWord`, `PrefixIncomparable`, `realWord`, `ghostWord`,
  `IsLeafSet`, `simpleExpand`, `IsFullRootedSubtree`, `subtreeLeaves`, `IsSimpleExpansionLeafSet`,
  `OrderedLeafSet`, `diagonalSubgroup` (`TauCeti.diagonalTorus`), and `IsGERing` (`Ring.IsGERing`).
- `Papers/arxiv_2607_10351/LeafSets.lean` — Section 2 and $d$-ary leaf-set foundations:
  refinement identity (`realWord_mul_ghostWord_eq_sum_layer`, Lemma 2.3 / `lem:refinement-identity`),
  $K$-linear independence of real path monomials (`linearIndependent_realWord`), Cuntz–Krieger
  matrix-unit characterization (`isLeafSet_iff_cuntzKrieger`, Lemma 2.1 / `lem:leaf-set-relations`),
  antichain extension (`exists_isLeafSet_superset_of_antichain`, Lemma 2.2 / `lem:extend-antichain`),
  and the unital $K$-algebra isomorphism $\Theta_C \colon M_n(L_K(1, d)) \simeq_K L_K(1, d)$
  (`thetaAlgEquiv`, `thetaUnitsEquiv`, Proposition 2.4 / `prop:theta-isomorphism`).
- `Papers/arxiv_2607_10351/TreeExpansions.lean` — Combinatorial equivalences among cylinder-partition
  leaf sets, simple-expansion leaf sets (`isLeafSet_iff_isSimpleExpansionLeafSet`), and leaf sets
  of finite full rooted $d$-ary subtrees (`isLeafSet_iff_exists_isFullRootedSubtree`), plus the
  cardinality formula $1 + r(d - 1)$ (`IsLeafSet.exists_card_eq`, `OrderedLeafSet.exists_card_eq`,
  `iteratedLeafSet`).
- `Papers/arxiv_2607_10351/GEReduction.lean` — Diagonal torus API (`diagonalSubgroup`,
  `diagSingleHom`) and $\mathrm{GE}$-ring reductions (Lemma 4.1 / `lem:GE-reduction` (i)–(iii):
  `diagSingleHom_zero_mem_elementarySubgroup_of_mem_commutator`,
  `exists_mul_mem_elementarySubgroup_map_diagonalSubgroup`,
  `elementarySubgroup_eq_top_of_isGERing_of_isPerfect`).
- `Papers/arxiv_2607_10351/LeafMatrix.lean` — Section 3 and Proposition 7.1: leaf-matrix
  presentations $u(A, M, B)$, multiplication and inverse formulas (`leafMatrix_mul`,
  `leafMatrixUnit_inv`, Lemma 3.1 and Proposition 3.2), $\mathrm{LM}_d(K)$ and
  $\mathrm{LGL}_d(K)$, scalar and corner transvections
  (`exists_leafMatrixSet_eq_one_add_smul_realWord_mul_ghostWord`,
  `one_add_sum_realWord_mul_ghostWord_mem_leavittGL`, `cornerTransvectionUnit_mem_leavittGL`,
  Proposition 3.4, Lemma 3.5, Theorem 3.6), non-closure of $\mathrm{LM}_2(K)$ under multiplication
  (`singleLeafCounterexampleUnit_notMem_leafMatrixSet`, Proposition 3.7), and image of elementary
  transvections under $\Theta_C$ (`map_elementarySubgroup_thetaUnitsEquiv_le_leavittGL`,
  Corollary 3.8 and Proposition 7.1).
- `Papers/arxiv_2607_10351/LopatkinNamBasis.lean` — Lopatkin–Nam normal-form basis $\mathcal{B}_d$
  (`IsLopatkinNamPair`, `lopatkinNamMonomial`, `span_lopatkinNamMonomial_eq_top`,
  `linearIndependent_lopatkinNamMonomial`, `lopatkinNamBasis`) and injectivity of base-change ring
  homomorphisms (`mapRingHom_roseQuiver_injective`).
- `Papers/arxiv_2607_10351/FinitenessAndCentralExt.lean` — Section 5 and Lemma 8.1: coefficient
  descent for finitely generated subgroups of $L_K(1, d)^\times$
  (`leavittAlgebra_subring_units_descent`, Lemma 5.1 / `lem:coefficient-descent`), finiteness of
  fields finitely generated as rings (`finite_of_fg_ring_field`, Lemma 5.2 / `lem:field-fg-ring`),
  necessity of field finiteness (`finite_of_fg_units_leavittAlgebra`), the general normal-generation
  criterion (`isFinitelyPresented_iff_isFinitelyNormallyGenerated_ker`), and the central-extension
  finite-presentability criterion (`isFinitelyPresented_iff_fg_ker_of_central`, Lemma 8.1 /
  `lem:central-finite-presentation`).
- `Papers/arxiv_2607_10351/DiagonalSubalgebra.lean` — Section 6 Cantor-space uniform-layer
  constancy lemmas (`exists_uniformLayer_const_of_locallyConstant`) and the diagonal subalgebra
  isomorphisms $\mathcal{D} \simeq_K C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K)$ and
  $\mathcal{D}^\times \simeq^* C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times)$
  (`diagonalSubalgebraAlgEquiv`, `diagonalSubalgebraUnitsEquiv`).
- `Papers/arxiv_2607_10351/MonomialSubgroup.lean` — Section 6 monomial matrices
  (`PaperLib.Matrix.GeneralLinearGroup.IsMonomial`, `isMonomialMatrix_coe_iff_isMonomial`),
  Higman–Thompson group $V = G_{2,1}$ (`thompsonV`,
  `thompsonVEquivThompsonGroupV : thompsonV K ≃* ThompsonGroupV`), and the semidirect product
  isomorphism $\mathcal{M}_2(K) \simeq C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \rtimes V$
  (`monomialSubgroupEquiv`, `monomialSubgroupEquivThompsonGroupV`, Proposition 6.1 /
  `prop:monomial-subgroup`).
- `Papers/arxiv_2607_10351/Subgroups.lean` — Section 6 strict subgroup inclusions
  $V \le \mathcal{M}_2(K) < L_K(1, 2)^\times$ (`thompsonV_le_monomialSubgroup`,
  `thompsonV_lt_monomialSubgroup_of_nontrivial`, `monomialSubgroup_eq_thompsonV_of_subsingleton`,
  `monomialSubgroup_lt_top`) and the injective stabilization embedding
  $\Phi \colon \mathrm{GL}_\infty(K) \hookrightarrow L_K(1, 2)^\times$ on canonical
  `TauCeti.StableGeneralLinearGroup K` landing in $\mathrm{LM}_2(K)$ (`glInfinityEmbedding`,
  `glInfinityEmbedding_injective`, `range_glInfinityEmbedding_subset_leafMatrixSet`, Proposition 6.2 /
  `prop:GL-infinity`).
- `Papers/arxiv_2607_10351/FullUnitGroup.lean` — Sections 3, 4, 5, and 7: Freeland's single-leaf-set
  subgroup equality (`freelandGL_eq_leavittGL`), vanishing of $K_1(L_K(1, 2))$ and perfection of
  $L_K(1, 2)^\times$ (`subsingleton_algebraicK1_leavittAlgebra_two`,
  `isPerfect_units_leavittAlgebra_two`, `elementarySubgroup_leavittAlgebra_two_eq_top`,
  Proposition 4.2), full unit group generation $\mathrm{LGL}_d(K) = L_K(1, d)^\times$
  (`leavittGL_two_eq_top`, `leavittGL_eq_top`, Theorems 4.3 and 7.2), fixed corner generation
  (`closure_cornerTransvectionUnit_two_eq_top`, `closure_petal_cornerTransvectionUnit_two_eq_top`,
  Corollary 4.4), and finite generation characterization $L_K(1, d)^\times \text{ f.g.} \iff
  |K| < \infty$ (`fg_units_leavittAlgebra_two_iff_finite`, `fg_units_leavittAlgebra_iff_finite`,
  Theorem 5.3 and Corollary 7.3).
- `Papers/arxiv_2607_10351/FinitePresentability.lean` — Section 8:
  - *Unconditional results*: rank-independent finite-presentability reduction among
    $L_K(1, d)^\times$, $L_K(1, d)^\times / K^\times$, $E_n(L_K(1, d))$, and finite normal
    generation of $K_2(n, L_K(1, d))$ in $\mathrm{St}_n(L_K(1, d))$
    (`isFinitelyPresented_units_iff_quotient_scalarUnits`,
    `isFinitelyPresented_units_iff_elementarySubgroup`, `tfae_of_admissible_ranks`,
    `isFinitelyPresented_elementarySubgroup_iff_isFinitelyNormallyGenerated_ker_toElementary`,
    `isFinitelyPresented_units_iff_isFinitelyNormallyGenerated_ker_toElementary`); unconditional
    sufficiency implications (`isFinitelyPresented_elementarySubgroup_of_fg_unstableK2`,
    `isFinitelyPresented_units_of_fg_unstableK2`,
    `isFinitelyPresented_units_of_fg_ker_stabilizeUnstableK2`); unconditional universal central
    extension $\mathrm{St}_n(R)/[\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ and Schur-multiplier /
    $H_2$ identifications (`isUniversalCentralExtension_toElementaryModCommutator`,
    `unstableK2ModCommutatorEquivSchurMultiplier`, `unstableK2ModCommutatorAddEquivH2`,
    `fg_schurMultiplier_elementarySubgroup_of_isFinitelyPresented`,
    `fg_H2_elementarySubgroup_of_isFinitelyPresented`); unconditional cyclic calculation of stable
    $K_2(L_{\mathbb{F}_q}(1, d))$ of order $\gcd(d - 1, q - 1)$
    (`stableK2LeavittEquivRootsOfUnity`, `isCyclic_algebraicK2_leavittAlgebra`,
    `card_algebraicK2_leavittAlgebra`, Proposition 8.3); unconditional automatic centrality from
    injective stabilization (`isCentralExtension_toElementary_of_injective_stabilizeUnstableK2`),
    stabilization-kernel finite-generation equivalence (`fg_unstableK2_iff_fg_ker_stabilizeUnstableK2`),
    and the full unconditional Corollary 8.4 part 2
    (`isFinitelyPresented_units_and_quotient_of_injective_stabilizeUnstableK2`); and over
    $\mathbb{F}_2$, the unconditional quotient Schur/$H_2$ identifications, forward direction of
    Corollary 8.5 part 2 (`fg_schurMultiplier_units_zmod_two_of_isFinitelyPresented`,
    `fg_H2_units_zmod_two_of_isFinitelyPresented`), and Corollary 8.5 part 3
    (`subsingleton_unstableK2_and_steinbergEquiv_zmod_two_of_injective`).
  - *Conditional on `hce`*: under the explicit centrality hypothesis
    `(hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension)` (or
    two-rank / existence centrality hypotheses), the four-way `List.TFAE` finite-presentability
    reduction, unquotiented Schur-multiplier / $H_2$ identifications, and unstable-$K_2$ rank
    independence for $n = 1 + r(d - 1) \ge 5$
    (`isFinitelyPresented_elementarySubgroup_iff_fg_unstableK2`,
    `isFinitelyPresented_units_iff_fg_unstableK2`, `tfae_isFinitelyPresented_units_leavittAlgebra`,
    `unstableK2LeavittEquivSchurMultiplier`, `unstableK2LeavittAddEquivH2`,
    `fg_unstableK2_iff_of_admissible_ranks`, Theorem 8.2), the biconditional stabilization-kernel
    criterion (`isFinitelyPresented_units_iff_fg_ker_stabilizeUnstableK2`, Corollary 8.4 part 1),
    and the unquotiented / biconditional $\mathbb{F}_2$ Schur-multiplier / $H_2$ specializations
    (`unstableK2ZModTwoEquivSchurMultiplierUnits`, `unstableK2ZModTwoAddEquivH2Units`,
    `isFinitelyPresented_units_zmod_two_iff_fg_schurMultiplier`,
    `isFinitelyPresented_units_zmod_two_iff_fg_H2`, Corollary 8.5 parts 1–2).

## Formalization Notes: Explicit Centrality Hypothesis (Section 8)

In Section 8 of `arXiv:2607.10351v1` (`FinitePresentability.lean`), the proof of Theorem 8.2 cites
Weibel (2013, *The $K$-book*, Chapter III, Proposition 5.5.1) for the assertion that the unstable
Steinberg epimorphism $\phi_n \colon \mathrm{St}_n(L_K(1, d)) \to E_n(L_K(1, d))$ is the universal
central extension of $E_n(L_K(1, d))$ for $n \ge 5$. In fact, van der Kallen (1977, *Another
presentation for Steinberg groups*, *Indag. Math.* 39(4), Theorem 1) and Weibel (2013,
Prop. III.5.5.1) prove that $\mathrm{St}_n(R)$ is **centrally closed** for arbitrary associative
rings with $n \ge 5$ (formalized unconditionally in
`PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed`), whereas centrality of the unstable
kernel $K_2(n, R) = \ker(\mathrm{St}_n(R) \to E_n(R))$ is established in the literature under
finite stable-rank hypotheses (e.g., $\mathrm{sr}(R) \le n - 2$ via van der Kallen / Tulenbaev) or
module-finiteness over the center, neither of which holds for the infinite-stable-rank
noncommutative algebra $L_K(1, d)$ ($d \ge 2$).

Unconditionally, central closedness of $\mathrm{St}_n(R)$ ($n \ge 5$) yields the universal central
extension $\bar{\phi}_n \colon \mathrm{St}_n(R) / [\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ with
kernel $K_2(n, R) / [\mathrm{St}_n(R), K_2(n, R)] \cong M(E_n(R)) \cong H_2(E_n(R), \mathbb{Z})$
(`isUniversalCentralExtension_toElementaryModCommutator`,
`unstableK2ModCommutatorEquivSchurMultiplier`, `unstableK2ModCommutatorAddEquivH2`), and every
result in Section 8 that does not require centrality of $K_2(n, L_K(1, d))$—including all
sufficiency implications of Theorem 8.2 and Corollary 8.4, the normal-generation equivalence,
all of Proposition 8.3, all of Corollary 8.4 part 2 (where injectivity of $\kappa_n$ also
automatically implies centrality via
`isCentralExtension_toElementary_of_injective_stabilizeUnstableK2`), and Corollary 8.5 part 3 plus
the forward direction of Corollary 8.5 part 2—is proved unconditionally. The remaining 11
declarations in `FinitePresentability.lean` that equate $K_2(n, L_K(1, d))$ (unquotiented by
$[\mathrm{St}_n, K_2(n, L_K(1, d))]$) with $M(E_n(L_K(1, d)))$ or deduce finite generation of
$K_2(n, L_K(1, d))$ from finite presentability of $E_n(L_K(1, d))$ take the explicit hypothesis
`(hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension)` (or `hce₁, hce₂`
for two-rank comparisons, or `∃ r : ℕ, 5 ≤ 1 + r * (d - 1) ∧ ...` for the $d$-only $\mathbb{F}_2$
biconditionals).
