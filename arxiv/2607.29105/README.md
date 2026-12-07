# Formalization of `arXiv:2607.29105`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brecht F. Verbeken, *The $N$-Prime Graph Question is equivalent to the Prime Graph Question* (`arXiv:2607.29105`, `arXiv math.GR`, 2026), from `nprime_pq_equivalence_proof.tex`.

## Formalization Notes

Paper: Brecht F. Verbeken, *The $N$-Prime Graph Question is equivalent to the Prime Graph Question* (`arXiv:2607.29105`).

None. All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in `nprime_pq_equivalence_proof.tex` (`arXiv:2607.29105`) were formalized faithfully in Lean 4 without discrepancy.

## Source & Attribution

- **Title**: *The N-Prime Graph Question is equivalent to the Prime Graph Question*
- **Author(s)**: Brecht F. Verbeken
- **Copyright**: Copyright © 2026 Brecht F. Verbeken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29105 (`arXiv:2607.29105v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, equations, propositions, theorems, corollaries, and remarks of the paper are formalized with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No discrepancy or error was found (`## Formalization Notes`).

All supporting group-theoretic and integral group-ring foundations referenced by the paper—including the $N$-prime graph $\Gamma_N(X)$, the Berman–Higman theorem, Hertweck's torsion-unit partial-augmentation support theorem, the Cohn–Livingstone prime-spectrum identity $\pi(V(\mathbb{Z}G)) = \pi(G)$, and the Margolis–del Río coprime-power formula—are also proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in the `PaperLib` modules imported by this formalization.

## Module Map

- `Papers/arxiv_2607_29105.lean`: root umbrella importing all modules of the formalization.
- `Papers/arxiv_2607_29105/DoubleArrow.lean`: symmetric edge-set operator `symEdgeSet`, the double-arrow principle (Lemma 2.1, `lem:double`), recovery of `Monoid.primeGraph` as the strict symmetric simple graph of `Group.nPrimeGraph`, and the dicyclic group $\mathrm{Dic}_{12} \cong \mathrm{QuaternionGroup}\; 3$ normalizer witness (Remark 3.2).
- `Papers/arxiv_2607_29105/Defs.lean`: identification $\pi(V(\mathbb{Z}G)) = \pi(G)$ (`primeSpectrumEquiv`), transported graphs `normalizedUnitsPrimeGraph` and `normalizedUnitsNPrimeGraph` on `Monoid.primeSpectrum G`, `PrimeGraphQuestion`, `NPrimeGraphQuestion`, conjugacy classes of prime order `conjClassesOfOrder`, partial-augmentation vanishing and unit-sum identities (eq. (3), `eq:support`), unit-conjugation invariance via additive commutators (eq. (4), `eq:conjugation`), and the coprime-power formula `partialAug_zpow_of_coprime` (Lemma 2.2, `lem:power`).
- `Papers/arxiv_2607_29105/Transfer.lean`: orbit-sum congruence modulo $q$ (`partialAug_sum_fixed_modEq`), existence of an $r$-fixed conjugacy class of order $p$ (`exists_fixed_conjClass_of_conj_zpow`), automizer/normalizer divisibility by $q$ (`dvd_natCard_normalizer_quot_centralizer_of_fixed_conjClass`), and arc transfer (`transfer_nPrime_arc`, Proposition 3.1, `prop:transfer`).
- `Papers/arxiv_2607_29105/Main.lean`: canonical embedding $G \hookrightarrow V(\mathbb{Z}G)$ (`normalizedUnitsOfHom`), forward inclusions, arc dichotomy (`mem_arcSet_normalizedUnitsNPrimeGraph_imp`), the exact arc formula `exact_arc_formula` (Theorem 1.1, `eq:identity`), equivalence `nPrimeGraphQuestion_iff_primeGraphQuestion` (Theorem 1.1, `eq:equivalence`) and universal form `forall_nPrimeGraphQuestion_iff_forall_primeGraphQuestion`, counterexample equivalence (`exists_order_mul_of_arc_notMem`, `not_nPrimeGraphQuestion_iff_not_primeGraphQuestion`, Corollary 1.2, `cor:counterexample`), affirmative class transfer `nPrimeGraphQuestion_of_primeGraphQuestion`, finite commutative groups, and witnesses on `Multiplicative (ZMod 6)` and `Equiv.Perm (Fin 3)`.
- `## Formalization Notes`: formalization notes record (`None.`).

### Supporting `PaperLib` Modules

- `PaperLib.GroupTheory.Order.NPrimeGraph`: definition of `Group.nPrimeGraph`, looplessness, cyclic normalizer characterizations, injective-homomorphism monotonicity, comparisons with `Monoid.primeGraph`, nilpotent groups, `MulEquiv.nPrimeGraphIso`, and witnesses on $\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$.
- `PaperLib.Algebra.MonoidAlgebra.BermanHigman`: unit-conjugation invariance of `classTraceLinearMap` and the Berman–Higman theorem for torsion units in $\mathbb{Z}[G]$.
- `PaperLib.Algebra.MonoidAlgebra.TorsionUnitSupport`: Hertweck's partial-augmentation vanishing theorem when $\mathrm{ord}(g) \nmid n$ for $u^n = 1$.
- `PaperLib.Algebra.MonoidAlgebra.PartialAugmentationPower`: `ConjClasses.zpow`, prime-order partial-augmentation vanishing and unit sum, $\pi(V(\mathbb{Z}G)) = \pi(G)$ (`MonoidAlgebra.primeSpectrum_normalizedUnits`), and the Margolis–del Río coprime-power partial-augmentation formula (`classTraceLinearMap_zpow_eq_sum_of_coprime`).

## Paper-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) |
|---|---|
| §1, $\pi(V(\mathbb{Z}G)) = \pi(G)$ | `Papers.arxiv_2607_29105.primeSpectrum_normalizedUnits_eq`, `primeSpectrumEquiv` |
| §1, $\mathrm{Sym}(E)$ | `Papers.arxiv_2607_29105.symEdgeSet` |
| §1, PQ & NPQ | `Papers.arxiv_2607_29105.PrimeGraphQuestion`, `NPrimeGraphQuestion` |
| Theorem 1.1 (`eq:identity`) | `Papers.arxiv_2607_29105.exact_arc_formula` |
| Theorem 1.1 (`eq:equivalence`) | `Papers.arxiv_2607_29105.nPrimeGraphQuestion_iff_primeGraphQuestion`, `forall_nPrimeGraphQuestion_iff_forall_primeGraphQuestion` |
| Corollary 1.2 (`cor:counterexample`) | `Papers.arxiv_2607_29105.exists_order_mul_of_arc_notMem`, `not_nPrimeGraphQuestion_iff_not_primeGraphQuestion` |
| §1, class transfer | `Papers.arxiv_2607_29105.nPrimeGraphQuestion_of_primeGraphQuestion` |
| Lemma 2.1 (`lem:double`) | `Papers.arxiv_2607_29105.double_arrow_principle`, `primeGraph_adj_iff_nPrimeGraph_adj_both` |
| §2, eq. (3) (`eq:support`) | `Papers.arxiv_2607_29105.partialAug_eq_zero_of_notMem_conjClassesOfOrder`, `sum_partialAug_conjClassesOfOrder_eq_one` |
| §2, eq. (4) (`eq:conjugation`) | `Papers.arxiv_2607_29105.units_conj_sub_eq_commutator`, `partialAug_commutator_eq_zero`, `partialAug_units_conj` |
| Lemma 2.2 (`lem:power`) | `Papers.arxiv_2607_29105.zpowPermOfConjClasses`, `partialAug_zpow_of_coprime`, `partialAug_zpow_perm_symm` |
| Proposition 3.1 (`prop:transfer`) | `Papers.arxiv_2607_29105.partialAug_sum_fixed_modEq`, `exists_fixed_conjClass_of_conj_zpow`, `dvd_natCard_normalizer_quot_centralizer_of_fixed_conjClass`, `transfer_nPrime_arc`, `transfer_nPrime_arc_of_spectrum` |
| Remark 3.2 | `Papers.arxiv_2607_29105.remark_three_two_witness` |
| §4, embedding & dichotomy | `Papers.arxiv_2607_29105.normalizedUnitsOfHom`, `arcSet_nPrimeGraph_subset_normalizedUnitsNPrimeGraph`, `mem_arcSet_normalizedUnitsNPrimeGraph_imp` |
| Finite abelian & non-vacuity witnesses | `Papers.arxiv_2607_29105.commGroup_nPrimeGraphQuestion`, `multiplicative_zmod_six_witness`, `perm_fin_three_witness` |
