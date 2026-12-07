# The Inversion Number of a Path-Reversed Tournament (`arXiv:2607.13829`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Yaping Mao, *"The inversion number of a path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and Pouzet"*, `arXiv:2607.13829` (`qn_inversion_number_v13.tex`).

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *The inversion number of a path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and Pouzet*
- **Author(s)**: Yaping Mao (Academy of Plateau Science and Sustainability and School of Mathematics and Statistics, Qinghai Normal University, Xining, Qinghai 810008, China)
- **Copyright**: Copyright © 2026 Yaping Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13829 (`arXiv:2607.13829v1`, `qn_inversion_number_v13.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_13829.lean` and `Papers/arxiv_2607_13829/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, and theorem in Sections 1–3 of `qn_inversion_number_v13.tex` is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external megatheorem axioms:

- **Path-reversed tournament $Q_n$ & decycling families (`Defs.lean`)**: Formalizes $Q_n$ on `Fin n` (`pathReversedTournament`) and on `{i : ℕ // 1 ≤ i ∧ i ≤ n}` (`pathReversedTournamentIcc`), proves their canonical isomorphism and tournament property, constructs $Q_n$ explicitly from the natural transitive tournament by reversing all consecutive pairs `(i, i + 1)` (`consecPairList`), establishes the correspondence between list inversions, finite-set decycling families (`IsDecyclingFinset`), and quiver acyclicity, and defines the fixed-order inversion number `fixedOrderInvNum`.
- **Constructive upper bound (`UpperBound.lean`)**: Formalizes the $\lfloor (n - 1) / 2 \rfloor$ disjoint two-vertex matching inversions `{2t + 1, 2t + 2}` (`upperBoundInversionList`, `upperBoundInversionFinset`), constructs the target transitive order `tauOrder`, and proves $\mathrm{inv}(Q_n) \le \lfloor (n - 1) / 2 \rfloor$ for all $n \ge 1$ (`invNum_pathReversedTournament_le`).
- **Linear-algebraic lower bound (`LowerBound.lean`)**: Formalizes the $\mathbb{F}_2$ parity inner-product identity (`dotProduct_eq_relOrderFlip_add_consec`), the augmented predecessor-difference vectors `diffVec` and pivot labels `pivotLabel`, the unit-pivot orthogonality lemma (`dotProduct_diffVec_eq`), the lower-triangular full-rank Gram matrix `pivotGramMatrix` yielding $\mathrm{inv}_\sigma(Q_n) \ge |\mathcal{H}(\sigma)|$ (`card_forcedPivotSet_le_fixedOrderInvNum`), and the augmented-path fiber counting bound $|\mathcal{H}(\sigma)| \ge \lfloor (n - 1) / 2 \rfloor$ (`div_two_le_card_forcedPivotSet`).
- **Main theorem (`MainTheorem.lean`)**: Combines the upper and lower bounds to prove $\mathrm{inv}(Q_n) = \lfloor (n - 1) / 2 \rfloor$ for every $n \ge 1$ (`invNum_pathReversedTournament` and `invNum_pathReversedTournament_floor`), resolving the conjecture of Belkhechine, Bouaziz, Boudabbous, and Pouzet.

## Section-to-Module Mapping

| Source section (`qn_inversion_number_v13.tex`) | Lean module(s) | Key declarations (`Papers.arxiv_2607_13829.*`) |
|:--- |:--- |:--- |
| Section 1: Introduction & definition of $Q_n$ | `Defs.lean` | `pathReversedTournament`, `pathReversedTournamentIcc`, `pathReversedTournamentIsoIcc`, `consecPairList`, `invertList_consecPairList_ofLinearOrder`, `invertFinset`, `IsDecyclingFinset`, `fixedOrderInvNum` |
| Section 1: Theorem 1.2 & BBBP Conjecture | `MainTheorem.lean` | `invNum_pathReversedTournament`, `invNum_pathReversedTournament_eq_div`, `invNum_pathReversedTournament_floor`, `invNum_pathReversedTournamentIcc`, `exists_min_decyclingFinset_pathReversedTournament`, `intended_domain_pathReversedTournament_witnesses` |
| Section 2: Theorem 2.1 | `UpperBound.lean` | `matchingInPair`, `upperBoundInversionList`, `upperBoundInversionFinset`, `tauPos`, `tauOrder`, `invertList_upperBoundInversionList`, `invNum_pathReversedTournament_le`, `invNum_pathReversedTournament_le_floor` |
| Section 3.1: Lemma 3.1 | `LowerBound.lean` | `relOrderFlip`, `consecIndicator`, `dotProduct_eq_relOrderFlip_add_consec` |
| Section 3.2: Lemma 3.2, Proposition 3.3, Lemma 3.4 | `LowerBound.lean` | `sigmaOrderIso`, `predOpt`, `augVec`, `diffVec`, `pivotLabel`, `dotProduct_diffVec_eq`, `forcedPivotSet`, `pivotGramMatrix`, `card_forcedPivotSet_le_fixedOrderInvNum`, `div_two_le_card_forcedPivotSet`, `div_two_le_invNum_pathReversedTournament` |
| Top-level paper export | `Papers.arxiv_2607_13829` | Re-exports `Defs`, `UpperBound`, `LowerBound`, `MainTheorem` |
