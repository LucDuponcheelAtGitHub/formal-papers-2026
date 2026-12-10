# Finite Borel Asymptotic Dimension of Bounded-to-One Commutative Monoid Actions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
- **Author(s)**: Ruijun Wang
- **Copyright**: Copyright © 2026 Ruijun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17177 (`arXiv:2609.17177v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Main theorem and all algebraic/combinatorial reductions (Sections 1–7)**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the explicit bound
  $$\mathrm{asdim}(M \curvearrowright X) \le N_r = \sum_{j=1}^r 3^j = \frac{3^{r+1} - 3}{2}$$
  for every bounded-to-one action $M \curvearrowright X$ of a finitely generated commutative monoid $M$ of Grothendieck rank $r$ (`thm_main`, `thm_main_forall_finset`).
- **Borel asymptotic dimension corollaries (Corollary 1.2 and commuting functions / nonfree part)**: Proved conditional on the explicit `Prop` hypothesis `ShinkoWeilacherYuAsdimEqProp` for the cited unrefereed preprint F. Shinko, F. Weilacher, and J. Yu, *Hyperfiniteness of bounded-to-one actions of commutative monoids* (`arXiv:2608.18439`, 2026, Corollary 5.16): equality of classical and Borel asymptotic dimension for bounded-to-one Borel actions of finitely generated commutative monoids on standard Borel spaces (`cor_borel`, `cor_commuting_funs_borel_asdim`). We also prove Borel measurability (`measurableSet_commutingFunsNonfreePart`), forward invariance (`commutingFunsNonfreePart_apply_mem`, `commutingFunsNonfreePart_vadd_mem`), induced-subgraph identification (`schreierGraph_commutingFunsNonfreePart_eq_induce`), and the $N_d$ Borel asymptotic dimension bound (`cor_commuting_funs_nonfreePart_borel_asdim`) on the nonfree part `commutingFunsNonfreePart`.
- **Hyperfiniteness corollaries (Corollary 1.3)**:
  - **Finitely generated commutative monoids (`cor_fg_hyperfinite`)**: Proved directly from `cor_borel` (conditional only on `ShinkoWeilacherYuAsdimEqProp`) via Conley–Jackson–Marks–Seward–Tucker-Drob (2023) in `PaperLib.SetTheory.Descriptive.HyperfiniteAsymptoticDimension`, with no additional conjectures.
  - **Countable commutative monoids — monotone exhaustion (`cor_countable_exhaustion_hyperfinite`)**: Proved directly from `cor_fg_hyperfinite` (conditional only on `ShinkoWeilacherYuAsdimEqProp`), showing that for any countable commutative monoid $M$, the orbit equivalence relation $E_M^X$ is the increasing union of a monotone sequence of $M$-invariant hyperfinite Borel equivalence relations induced by finitely generated submonoids exhausting $M$.
  - **Separated open-conjecture-conditional countable reduction (`cor_countable_hyperfinite_of_unionConjecture`)**: In a separate section of `MainTheorem.lean`, we record that combining `cor_countable_exhaustion_hyperfinite` with the open Union Problem (`Setoid.HyperfiniteBorelUnionConjecture`, Gao 2009 Open Problem 7.3.1) yields hyperfiniteness of $E_M^X$. See `## Formalization Notes` below.

## Section-to-Module Mapping

| Source Section (`FinAsdim.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2609_17177`) |
| --- | --- | --- |
| §1 Introduction (Theorem 1.1, Corollary 1.2, nonfree part, Corollary 1.3) | [`MainTheorem.lean`](Papers/arxiv_2609_17177/MainTheorem.lean) | `thm_main`, `thm_main_forall_finset`, `cor_borel`, `commutingFunsAddAction`, `cor_commuting_funs_borel_asdim`, `commutingFunsNonfreePart`, `measurableSet_commutingFunsNonfreePart`, `commutingFunsNonfreePart_apply_mem`, `schreierGraph_commutingFunsNonfreePart_eq_induce`, `cor_commuting_funs_nonfreePart_borel_asdim`, `cor_fg_hyperfinite`, `cor_countable_exhaustion_hyperfinite`, `cor_countable_hyperfinite_of_unionConjecture`, `nonfreeAndFreeShiftAction` |
| §2 Preliminaries: monoids, actions, quasi-isometries & Schreier metrics | [`Defs.lean`](Papers/arxiv_2609_17177/Defs.lean) | `rankBound`, `IsBoundedToOneAction`, `wordLength`, `finWordLength`, `schreierGraph`, `schreierEMetricSpace`, `HasSchreierAsymptoticDimLE`, `IsQuasiIsometricEmbedding`, `IsQuasiIsometry`, `IsQuasiIsometric`, `orbitSetoid`, `ShinkoWeilacherYuAsdimEqProp` |
| §2 Asymptotic dimension, colored covers & unions (Lemmas 2.2, 2.3, 2.4) | [`AsdimPrelims.lean`](Papers/arxiv_2609_17177/AsdimPrelims.lean) | `lem_qi`, `lem_qi_hasAsymptoticDimLE_iff`, `lem_colored`, `hasAsymptoticDimLE_iff_hasPartitionAsdimLE`, `hasAsymptoticDimLESet_union_of_enat`, `hasAsymptoticDimLESet_iUnion_finset_of_enat`, `lem_finite_union` |
| §3 Schreier metrics, future formula & quotients (Lemmas 3.1, 3.2) | [`SchreierMetric.lean`](Papers/arxiv_2609_17177/SchreierMetric.lean) | `schreierGraph_edist_eq_iInf_wordLength`, `subtypeVal_vadd_image_isQuasiIsometry`, `id_isQuasiIsometry_schreier`, `id_isEMetricQuasiIsometric_schreier`, `quotientMk_isQuasiIsometry`, `IsBoundedToOneAction.quotient` |
| §4 Passing to cancellative submonoids (Lemmas 4.1, 4.2, Corollary 4.3, Lemma 4.4) | [`Cancellation.lean`](Papers/arxiv_2609_17177/Cancellation.lean) | `isNoetherianRing_addMonoidAlgebra_of_fg`, `cancellativeClosure`, `lem_uniform`, `cancellativeQuotient`, `cor_cancellation`, `collisionSet`, `collisionQuotient`, `lem_collision` |
| §5 Removing torsion & lattice reduction (Lemma 5.1, Proposition 5.2, Corollary 5.3) | [`Torsion.lean`](Papers/arxiv_2609_17177/Torsion.lean) | `exists_add_finset_subset`, `torsionFreeQuotient`, `prop_torsion`, `cor_lattice_reduction` |
| §6 Locally free regions & greedy lattice rules (Lemmas 6.1, 6.2, Corollary 6.4) | [`LatticeRule.lean`](Papers/arxiv_2609_17177/LatticeRule.lean), [`LocalFreeness.lean`](Papers/arxiv_2609_17177/LocalFreeness.lean) | `latticeWindowRule`, `latticeWindowShift`, `lem_lattice_rule`, `lem_compression`, `cor_local` |
| §7 Proof of the main theorem (Theorem 1.1, Corollaries 1.2, 1.3) | [`MainTheorem.lean`](Papers/arxiv_2609_17177/MainTheorem.lean) | `thm_main`, `thm_main_forall_finset`, `cor_borel`, `cor_commuting_funs_borel_asdim`, `cor_commuting_funs_nonfreePart_borel_asdim`, `cor_fg_hyperfinite`, `cor_countable_exhaustion_hyperfinite`, `cor_countable_hyperfinite_of_unionConjecture` |

## Formalization Notes

- **Corollary 1.3 (countable vs. finitely generated hyperfiniteness)**: The preprint states Corollary 1.3 for arbitrary countable commutative monoids without a proof. From the paper's own Corollary 1.2 together with Conley–Jackson–Marks–Seward–Tucker-Drob (2023), hyperfiniteness follows directly for every **finitely generated** commutative monoid (`cor_fg_hyperfinite`, conditional only on `ShinkoWeilacherYuAsdimEqProp` for `[SWY, Corollary 5.16]`). For an arbitrary countable commutative monoid $M$, exhausting $M$ by finitely generated submonoids yields a monotone decomposition of $E_M^X$ into $M$-invariant hyperfinite Borel equivalence relations (`cor_countable_exhaustion_hyperfinite`, still conditional only on `ShinkoWeilacherYuAsdimEqProp`). Passing from a general increasing union of hyperfinite Borel equivalence relations to hyperfiniteness of the union is the open Union Problem (`Setoid.HyperfiniteBorelUnionConjecture`, Gao 2009 Open Problem 7.3.1), whereas the unconditional countable theorem is established in the external preprint `[SWY, Theorem 1.5]` cited in Section 1. To avoid conflating the proved finitely generated theorem with an open-conjecture-conditional reduction, `MainTheorem.lean` separates `cor_fg_hyperfinite` and `cor_countable_exhaustion_hyperfinite` from the explicitly named conditional reduction `cor_countable_hyperfinite_of_unionConjecture`.
- **Lemma 2.3 (separation scale in the binary union proof)**: In the proof of Lemma 2.3 (`hasAsymptoticDimLESet_union_of_enat`), the families covering $B$ are chosen to be $(2D + 3s)$-disjoint (rather than $(D + 3s)$-disjoint as written in the proof sketch of Lemma 2.3 in `FinAsdim.tex`), ensuring that distinct enlarged sets remain strictly more than $s$-separated even when comparing points in attached $U$-sets of diameter $D$ on both sides.

## Related formalizations

- [https://github.com/RayjunWang/FinAsdim](https://github.com/RayjunWang/FinAsdim) — Independent Lean 4 formalization referencing arXiv:2609.17177.
- [https://github.com/RayjunWang/GraphHomomorphism](https://github.com/RayjunWang/GraphHomomorphism) — Independent Lean 4 formalization referencing arXiv:2609.17177.
