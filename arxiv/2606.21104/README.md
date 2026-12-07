# Formalization of `arXiv:2606.21104`: *On the Weak Right Order of Right-Angled Coxeter Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Harrison Gimenez, *"On the Weak Right Order of Right-Angled Coxeter Systems"* (`arXiv:2606.21104`, CC BY 4.0).

## Source & Attribution

- **Title**: *On the Weak Right Order of a Right-Angled Coxeter System*
- **Author(s)**: Harrison Gimenez
- **Copyright**: Copyright © 2026 Harrison Gimenez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21104 (`arXiv:2606.21104v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Harrison Gimenez, *"On the Weak Right Order of Right-Angled Coxeter
Systems"* (`arXiv:2606.21104`, compiled source
`on_the_WRO_of_a_RACS.tex`, 724 lines, 31 numbered items across
Sections 1–2 plus unnumbered definitions and remarks; zero figures), built on the canonical
Coxeter-system, weak-order, and labeled-heap carriers of `TauCeti`
(`TauCeti.GroupTheory.Coxeter.*`) and `PaperLib`
(`PaperLib.GroupTheory.Coxeter.FullyCommutative`,
`PaperLib.GroupTheory.Coxeter.ReflectionCocycle`,
`PaperLib.GroupTheory.Coxeter.TitsCone`,
`PaperLib.Combinatorics.CoxeterPoset.WeakLattice`).

* **Complete coverage under standard Lean axioms**: All 31 compiled numbered items (Conjecture 1.1,
  Theorems 1.2, 1.4, 1.5, Corollary 1.3, Definitions 2.1–2.5, 2.13–2.15, 2.19, 2.21, Theorems
  2.6–2.7, and Propositions 2.8–2.12, 2.16–2.18, 2.20, 2.22–2.26), along with unnumbered
  definitions, are formalized completely with zero `sorry`s and only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
* **Open conjecture predicate**: The Hart–Rowley conjecture (Conjecture 1.1) is formalized as a
  `Prop` definition `CoxeterSystem.HartRowleyConjecture` rather than assumed as an axiom.
* **Formalization notes**: None (`## Formalization Notes`).

## Module Map

* [`Papers/arxiv_2606_21104.lean`](Papers/arxiv_2606_21104/): top-level umbrella re-exporting all
  paper modules inside namespace `Papers.arxiv_2606_21104`.
* [`Papers/arxiv_2606_21104/HeapOrderIdeals.lean`](Papers/arxiv_2606_21104/HeapOrderIdeals.lean): right-angled Coxeter
  system predicate (`IsRightAngledCoxeterSystem`), maximal/minimal heap vertex removal and descent
  characterizations, the order-ideal correspondence (`idealElement`), covering chains
  (`IsCoveringChainAt`, `maxCoveringChainLen`, `IsMaxCoveringChainAt`), and uniqueness of the
  labeled order ideal realizing `x ≤_R w`.
* [`Papers/arxiv_2606_21104/AncestorProperty.lean`](Papers/arxiv_2606_21104/AncestorProperty.lean): characterization of
  right weak joins via unions of labeled order ideals, closure of bounded involutions under right
  weak joins, the ancestor property for non-identity fully commutative elements and right-angled
  Coxeter systems, and the concrete non-abelian `D_∞` witness
  `infDihedral_nonabelian_rightAngled_witness` (instantiated on `CoxeterMatrix.infiniteDihedral`).
* [`Papers/arxiv_2606_21104/MeetIntersection.lean`](Papers/arxiv_2606_21104/MeetIntersection.lean): order characterization
  via `N(w)` (`leftInversions`), principal ideal elements and palindromic reflections, bijection
  between `cs.heap w` and `cs.leftInversions w`, reducedness and prefix uniqueness of palindromic
  reflection words, meet preservation `N(x ∧ y) = N(x) ∩ N(y)`, Gimenez's meet-intersection
  characterization (`isRightAngledCoxeterGeneratingSet_iff`), and positive (`D_∞` via
  `CoxeterMatrix.infiniteDihedral`) / negative (`I₂(3) ≅ S₃`) concrete witnesses.
* [`PaperLib/GroupTheory/Coxeter/FullyCommutative.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/FullyCommutative.lean):
  shared paper-independent theory supplying `CoxeterMatrix.IsRightAngled`, `LabeledHeap.Heap`,
  `LabeledHeap.HeapHom`, `LabeledHeap.HeapIso`, `CoxeterMatrix.wordHeap`, `CoxeterSystem.heap`,
  `CoxeterSystem.IsFullyCommutative`, `CoxeterSystem.HasAncestorProperty`,
  `CoxeterSystem.HartRowleyConjecture`, simple-reflection conjugacy rigidity in right-angled
  systems (`CoxeterMatrix.IsRightAngled.simple_isConj_iff`), and Stembridge's heap well-definedness
  and weak-order downward closure.
* [`PaperLib/GroupTheory/Coxeter/ReflectionCocycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/ReflectionCocycle.lean):
  shared paper-independent theory supplying `ReflectionSystem.IsReflectionGeneratingSet`,
  `ReflectionSystem.reflectionSet`, `ReflectionSystem.IsReflectionCocycle`,
  `ReflectionSystem.IsCoxeterGeneratingSet`,
  `ReflectionSystem.IsRightAngledCoxeterGeneratingSet`, and Dyer's cocycle theorem
  (`ReflectionSystem.isCoxeterGeneratingSet_iff`).

## Source Correspondence

| Source item (`on_the_WRO_of_a_RACS.tex`) | Lean declaration(s) |
|:--- |:--- |
| Sec. 1 (`L206–228`): Coxeter matrix, RACS, Coxeter system | `CoxeterMatrix`, `CoxeterMatrix.IsRightAngled`, `CoxeterSystem`, `Papers.arxiv_2606_21104.IsRightAngledCoxeterSystem` |
| Sec. 1 (`L230–231`): Ancestor property | `CoxeterSystem.HasAncestorProperty` |
| Conjecture 1.1 (`L232–234`, Hart–Rowley) | `CoxeterSystem.HartRowleyConjecture` |
| Theorem 1.2 (`\label{solvedconj}`, `L239–241`) | `Papers.arxiv_2606_21104.hasAncestorProperty_of_isFullyCommutative` |
| Corollary 1.3 (`L244–246`) | `Papers.arxiv_2606_21104.hasAncestorProperty_of_isRightAngled` |
| Sec. 1 (`L248–260`): Reflection system, `T`, reflection cocycle | `ReflectionSystem.IsReflectionGeneratingSet`, `ReflectionSystem.reflectionSet`, `ReflectionSystem.IsReflectionCocycle` |
| Theorem 1.4 (`\label{dyerthm}`, `L263–268`, Dyer) | `ReflectionSystem.isCoxeterGeneratingSet_iff`, `ReflectionSystem.existsUnique_isReflectionCocycle_of_isCoxeterGeneratingSet`, `ReflectionSystem.exists_coxeterSystem_of_isReflectionCocycle`, `CoxeterSystem.leftInversions_eq_reflectionSet_sep_of_simple_eq` |
| Theorem 1.5 (`\label{gimenezracsthm}`, `L271–273`) | `Papers.arxiv_2606_21104.MeetIntersectionCondition`, `Papers.arxiv_2606_21104.isRightAngledCoxeterGeneratingSet_iff` |
| Defs. 2.1–2.3 (`L277–302`): `A`-heap, morphism, isomorphism | `LabeledHeap.Heap`, `LabeledHeap.HeapHom`, `LabeledHeap.HeapIso`, `LabeledHeap.HeapHom.exists_inv_iff_exists_heapIso` |
| Defs. 2.4–2.5 (`L304–315`): Fully commutative element & word heap | `CoxeterSystem.IsFullyCommutative`, `CoxeterMatrix.wordHeap` |
| Theorem 2.6 (`\label{welldefthm}`, `L317–319`, Stembridge) | `CoxeterSystem.IsFullyCommutative.wordHeap_iso`, `CoxeterSystem.heap`, `CoxeterSystem.IsFullyCommutative.heapIsoWordHeap` |
| Theorem 2.7 (`\label{fullcommweakorderthm}`, `L328–330`, Stembridge) | `CoxeterSystem.IsFullyCommutative.of_leftWeakLE_or_rightWeakLE`, `.of_rightWeakLE`, `.of_leftWeakLE` |
| Proposition 2.8 (`\label{removemaxprop}`, `L337–352`, parts 1–5) | `isRightDescent_iff_exists_isMax_heap`, `exists_isMax_heapIso_mul_simple`, `ne_label_of_isMax_ne`, `heapIso_mul_simple_of_isMax`, `eq_iff_nonempty_heapIso` |
| Proposition 2.9 (`\label{removeminprop}`, `L370–384`, parts 1–4) | `isLeftDescent_iff_exists_isMin_heap`, `exists_isMin_heapIso_simple_mul`, `ne_label_of_isMin_ne`, `heapIso_simple_mul_of_isMin` |
| Sec. 2 (`L389`): Labeled order ideals of `H(w)` | `IsLowerSet` + `LabeledHeap.Heap.subheap` |
| Proposition 2.10 (`\label{existscorrprop}`, `L392–400`) | `existsUnique_rightWeakLE_heapIso_subheap`, `idealElement` |
| Proposition 2.11 (`\label{mustbecompprop}`, `L410–412`) | `comparable_of_heap_label_eq` |
| Proposition 2.12 (`\label{equividealprop}`, `L423–431`) | `rightWeakLE_iff_exists_isLowerSet_heapIso` |
| Defs. 2.13–2.15 (`L442–456`): Covering relation, covering chains at `q`, maximal chains | `CovBy`, `IsCoveringChainAt`, `maxCoveringChainLen`, `IsMaxCoveringChainAt` |
| Proposition 2.16 (`\label{uniqueidealprop}`, `L461–463`) | `unique_isLowerSet_heapIso_of_rightWeakLE` |
| Proposition 2.17 (`\label{joinidealprop}`, `L471–480`) | `isLUB_rightWeak_of_heapIso_union`, `rightWeakBddSup_eq_of_heapIso_union` |
| Proposition 2.18 (`\label{joinisinvolution}`, `L488–490`) | `rightWeakJoin_involution`, `rightWeakBddSup_sq_eq_one` |
| Def. 2.19 (`L524–526`): Left reflection inversion set `N(w)` | `CoxeterSystem.leftInversions` |
| Proposition 2.20 (`\label{weakrequivreflcocycle}`, `L528–532`) | `rightWeakLE_iff_leftInversions_subset` |
| Def. 2.21 & Proposition 2.22 (`\label{welldefreflection}`, `L538–550`) | `principalIdealElement`, `principalReflection`, `principalReflection_isReflection`, `principalReflection_eq_wordProd_palindromic`, `principalReflection_eq_wordProd_conj` |
| Proposition 2.23 (`\label{racsreflbijection}`, `L562–567`) | `principalReflection_mem_leftInversions`, `principalReflection_injective`, `principalReflection_bijOn_leftInversions`, `principalReflectionEquiv` |
| Proposition 2.24 (`\label{reflwordreduced}`, `L600–608`) | `isReduced_palindromic_principalReflection` |
| Proposition 2.25 (`\label{reflwordequal}`, `L623–631`) | `wordProd_prefix_eq_of_palindromic_isReduced` |
| Proposition 2.26 (`\label{gimenezthmonedirection}`, `L639–641`) | `leftInversions_rightWeakInf` |

## Concrete Witnesses

* `Papers.arxiv_2606_21104.infDihedral_nonabelian_rightAngled_witness`: uses the canonical
  infinite dihedral Coxeter matrix `CoxeterMatrix.infiniteDihedral` (`D_∞` on `Fin 2`,
  `PaperLib.GroupTheory.Coxeter.TitsCone`), verifies non-abelianity (`s₀ s₁ ≠ s₁ s₀`) via an
  explicit action on `ℤ`, and proves `HasAncestorProperty (s₀ * s₁)`.
* `Papers.arxiv_2606_21104.infiniteDihedral_concrete_witness`: verifies on
  `CoxeterMatrix.infiniteDihedral` that `Set.range cs.simple` in `D_∞` is a right-angled Coxeter
  generating set whose left inversion cocycle satisfies `MeetIntersectionCondition`.
* `Papers.arxiv_2606_21104.dihedralThree_not_meetIntersection`: shows on `I₂(3) ≅ S₃` that
  `s₀` and `s₁` are conjugate, so `Set.range cs.simple` fails `IsRightAngledCoxeterGeneratingSet`
  and `cs.leftInversions` fails `MeetIntersectionCondition`.
