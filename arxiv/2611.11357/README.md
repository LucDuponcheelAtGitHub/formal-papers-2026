# Formalization of `arXiv:2611.11357v1`: *A divisorial domain with non-Prüfer normalization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viet-Hoang Tran's paper *"A divisorial domain with non-Prüfer normalization"* (`arXiv:2611.11357v1`).

All compiled definitions, lemmas, propositions, corollaries, and the main theorem are formalized completely and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `megatheorem` axioms.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, corollaries, and the main theorem in `main.tex` (`arXiv:2611.11357v1`) were formalized faithfully under standard Lean axioms.

## Source & Attribution

- **Title**: *A divisorial domain with non-Pr\"ufer normalization*
- **Author(s)**: Viet-Hoang Tran
- **Copyright**: Copyright © 2026 Viet-Hoang Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11357 (`arXiv:2611.11357v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv-2611.11357.lean` (`Papers.arxiv_2611_11357`): root export module.
- `Papers/arxiv-2611.11357/DoubleAnnihilator.lean`: quotient completeness (`isAdicComplete_quotient`) and Lemma `lem:ann` (`isInjectiveEnvelope_self_of_squareZero`, `annihilator_annihilator_eq_of_squareZero`, `colon_colon_eq_of_squareZero`).
- `Papers/arxiv-2611.11357/Derivation.lean`: base field $k = \mathbf{F}_p(t_1, t_2, \ldots)$ (`baseField p`), power series ring $S = k\llbracket x, y \rrbracket$ (`powerSeriesRing p`), countability of $E = E_S(k)$ (`countable_hullModule`), Lemma `lem:derivation` (`exists_surjective_derivation`), and construction of $R = \ker \delta$ (`RingR p`) with $\mathrm{Frac}(R) = \mathrm{Frac}(S)$, $\overline{R} \simeq S$, $\dim R = 2$, and $\neg \mathrm{IsPruferDomain}\, S$.
- `Papers/arxiv-2611.11357/Divisorial.lean`: Proposition `prop:quotient` (`quotientHom_surjective`, `sq_ker_quotientHom_eq_bot`, `ker_quotientHom_equiv_torsionBySet`, `exists_isInjectiveEnvelope_ker_quotientHom`) and divisoriality of all nonzero ideals of `RingR p` (`isDivisorial_coeIdeal_RingR`, `isDivisorialDomain_RingR`).
- `Papers/arxiv-2611.11357/UpperToZero.lean`: Corollary `cor:upper` (`isUpperToZero_upperToZeroQ`, `upperToZeroQ_lt_map_C_maximalIdeal`, `map_C_maximalIdeal_ne_top`, `isTClosed_map_C_maximalIdeal`), failure of the UM$t$ condition (`not_isUMtDomain_RingR`), non-Prüfer normalization (`not_isPruferDomain_integralClosure_RingR`), and Theorem `thm:main` (`main_theorem_RingR`, `exists_divisorial_domain_non_prufer_normalization`).
- Shared reusable foundations in `PaperLib`:
  - `PaperLib/RingTheory/MultiplicativeIdeal/DivisorialDomain.lean`: general theory of divisorial domains (`Ring.IsDivisorialDomain`), uppers to zero (`Polynomial.IsUpperToZero`), UM$t$-domains (`Ring.IsUMtDomain`), polynomial extensions of divisorial ideals (`FractionalIdeal.isDivisorial_map_polynomial`), and Dedekind/polynomial witnesses.

## Source Correspondence

| Compiled TeX label | Lean declaration(s) in `Papers.arxiv_2611_11357` |
|:--- |:--- |
| Theorem `thm:main` (`main.tex:72-78`) | `exists_divisorial_domain_non_prufer_normalization`, `main_theorem_RingR` |
| Lemma `lem:derivation` (`main.tex:92-95`) | `exists_surjective_derivation`, `chosenDerivation`, `chosenDerivation_surjective` |
| Section 2 properties (`main.tex:116-125`) | `RingR`, `isLocalRing_RingR`, `isIntegral_powerSeriesRing_of_RingR`, `isFractionRing_RingR`, `integralClosure_RingR_equiv`, `ringKrullDim_RingR`, `not_isPruferDomain_powerSeriesRing` |
| Lemma `lem:ann` (`main.tex:129-135`) | `isInjectiveEnvelope_self_of_squareZero`, `annihilator_annihilator_eq_of_squareZero`, `colon_colon_eq_of_squareZero` |
| Proposition `prop:quotient` (`main.tex:161-164`) | `quotientHom_surjective`, `sq_ker_quotientHom_eq_bot`, `ker_quotientHom_equiv_torsionBySet`, `exists_isInjectiveEnvelope_ker_quotientHom` |
| Section 3 divisoriality (`main.tex:187-203`) | `isDivisorial_coeIdeal_RingR`, `isDivisorialDomain_RingR` |
| Corollary `cor:upper` (`main.tex:214-232`) | `upperToZeroQ`, `isUpperToZero_upperToZeroQ`, `upperToZeroQ_lt_map_C_maximalIdeal`, `map_C_maximalIdeal_ne_top`, `isTClosed_map_C_maximalIdeal`, `not_isUMtDomain_RingR` |

## Verification

```bash
lake build PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
lake exe runLinter --no-build PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
lake exe axioms --module 'Papers.arxiv_2611_11357'
```
