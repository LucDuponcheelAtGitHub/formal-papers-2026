# A Solution to Haagerup's Problem: Normality of Weights is Commutatively Determined

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David P. Blecher and Ikhan Choi (2026), *A solution to Haagerup's problem: Normality of weights is commutatively determined* ([arXiv:2610.35774](https://arxiv.org/abs/2610.35774), compiled source `cnw.tex`).

## Source & Attribution

- **Title**: *A solution to Haagerup's problem: Normality of weights is commutatively determined*
- **Author(s)**: David P. Blecher, Ikhan Choi
- **Copyright**: Copyright © 2026 David P. Blecher, Ikhan Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35774 (`arXiv:2610.35774v1`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Code License**: Apache License 2.0 (see [`formalization.yaml`](formalization.yaml))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, theorems, corollaries, and proofs in `cnw.tex` (excluding commented-out `\iffalse ... \fi` text) are formalized inside `namespace Papers.arxiv_2610_35774` and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical shared operator-algebraic carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.Analysis.CStarAlgebra.{Weight,CombesWeight,Hereditary}`, `PaperLib.Analysis.VonNeumannAlgebra.{Weights,Predual,ExtendedPositiveCone}`, and `PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra`).

## Module Map

| File | Role |
|:--- |:--- |
| `Papers/arxiv-2610.35774.lean` | Root module exporting the formalization |
| `Papers/arxiv-2610.35774/Defs.lean` | Core predicates (`PreservesNormSums`, `PreservesUltraweakSums`, `(FS_c)`, complete additivity, extended-positive and operator-valued weights) and ultraweak inclusion bridges |
| `Papers/arxiv-2610.35774/CStarClosability.lean` | Piecewise-linear cutoff functions, right orthogonal sequences, and closability of the semi-cyclic GNS map |
| `Papers/arxiv-2610.35774/EgorovOrderDensity.lean` | Non-commutative Egorov theorem and order-density for ultraweakly dense hereditary $C^*$-subalgebras |
| `Papers/arxiv-2610.35774/CommutativeCStar.lean` | Closedness of $\Lambda_\varphi$, `Theorem: C*`, $C^*$-algebraic Haagerup's second problem, and spectral finite-spectrum recovery |
| `Papers/arxiv-2610.35774/WStarStructure.lean` | Semi-finite predual inclusion $F^* \subseteq M_*$, support projection reduction, and directed-supremum preservation |
| `Papers/arxiv-2610.35774/CommutativeWStar.lean` | Complete-additivity normality equivalence, Haagerup's second problem, `Theorem: W*`, and non-abelian non-vacuity witnesses |
| `Papers/arxiv-2610.35774/OperatorValued.lean` | Extended positive cone supremum/order lemma, Zorn MASA extension, operator-valued & MASA determination theorem and corollary, and non-vacuity witness |

## Source Correspondence

| Source item (`cnw.tex`) | Lean declaration (`Papers.arxiv_2610_35774.*`) |
|:--- |:--- |
| Section 1, Theorem 1.1 (`Theorem: C*`, lines 44–53) | `theorem_cstar_tfae` |
| Section 1, Theorem 1.2 (`Theorem: W*`, lines 55–65) | `theorem_wstar_tfae` |
| Section 1, Preliminaries (lines 67–107) | `CStarAlgebra.IsWeight`, `CStarAlgebra.weightGNSMap`, `VonNeumannAlgebra.PreservesDirectedSuprema`, `Defs.lean` predicates |
| Section 2, Lemma 2.1 (`Lemma: Right orthogonal sequences`, lines 123–138) | `right_orthogonal_series_mem_weightLeftIdeal` |
| Section 2, Theorem 2.2 (`(1) => (3)` in `Theorem: C*`, lines 141–288) | `weightGNSMap_closable_of_preservesCommutativeNormSums`, `weightGNSMap_closed_of_preservesCommutativeNormSums`, `isNormLowerSemicontinuous_of_preservesCommutativeNormSums` |
| Section 2, Corollary 2.3 (`cor:commutative-lsc`, lines 290–292) | `cor_commutative_lsc` |
| Section 2, Corollary 2.4 (`cor:spectral-recovery-lsc`, lines 296–351) | `cor_spectral_recovery_lsc_cstar`, `cor_spectral_recovery_lsc_vna`, `HasSpectralFiniteRecovery` |
| Section 2, Lemma 2.5 (`Lemma: Non-commutative Egorov theorem`, lines 359–373) | `noncommutative_egorov`, `noncommutative_egorov_of_tendsto_ultraweak` |
| Section 2, Lemma 2.6 (`Lemma: Non-commutative order-density`, lines 376–386) | `noncommutative_order_density` |
| Section 2, Theorem 2.7 (`(i)–(iii)` normality & complete additivity, lines 389–458) | `wstar_normal_tfae_of_completelyAdditive`, `isSupOfNormalPositiveFunctionals_of_completelyAdditive_of_lsc`, `preservesDirectedSuprema_of_completelyAdditive_of_lsc` |
| Section 2, Corollary 2.8 (`Haagerup's second problem`, lines 551–555) | `cor_haagerup_second_problem` |
| Section 3, Lemma 3.1 (Extended positive cone & Lemma, lines 559–586) | `VonNeumannAlgebra.ExtendedPositive`, `section3_lemma_isLUB_directedSet`, `section3_lemma_isLUB_directedNet`, `section3_lemma_eq_iff`, `section3_lemma_le_iff` |
| Section 3, Theorem 3.2 (`thm:operator-valued-commutative-determination`, lines 609–636) | `thm_operator_valued_commutative_determination`, `thm_operator_valued_tfae_with_masa`, `thm_operator_valued_normal_of_masa`, `exists_isMaximalAbelianSubalgebra_of_isAbelian` |
| Section 3, Corollary 3.3 (`Operator-valued weights`, lines 641–646) | `cor_operator_valued_commutative_determination`, `cor_operator_valued_normal_iff_masa` |

## Formalization Notes

- In `EgorovOrderDensity.lean`, `noncommutative_egorov` and `noncommutative_egorov_of_tendsto_ultraweak` include the explicit `[Nontrivial H]` typeclass hypothesis on the underlying Hilbert space `H`. This makes explicit the implicit non-degeneracy assumption in Lemma 2.5 of `cnw.tex`, which is required for a normal state and a nonzero projection `p ≠ 0` to exist in `M`.
