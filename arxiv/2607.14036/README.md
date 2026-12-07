# Groups with Finitely Many Shortlex Cones (`arXiv:2607.14036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Groups with Finitely Many Shortlex Cones* (`arXiv:2607.14036v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Groups with Finitely Many Shortlex Cones*
- **Author(s)**: Lucía Asencio-Martín, Paloma López-Larios
- **Copyright**: Copyright © 2026 Lucía Asencio-Martín, Paloma López-Larios (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2607.14036> (`arXiv:2607.14036v1`, 2026-07-15); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries in Sections 1–4 of the source archive (`main.tex`, `sec_intro.tex`, `defs.tex`, `sec_sl_fftp.tex`, `sec_fftp_vs_slfftp.tex`) are formalized in `Papers.arxiv_2607_14036` under standard Lean axioms.

**Scope note on cited literature**: The prose remarks in Section 1 (`sec_intro.tex:16`) and Section 3 (`sec_sl_fftp.tex:252-254`) concerning the Heisenberg group—specifically that it has rational growth (citing Duchin–Shapiro) while lacking a regular set of shortlex representatives for any ordering of standard generators (citing Warshall)—summarize external cited results and are not formalized in Lean.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2607_14036.lean](Papers/arxiv_2607_14036/) | Root aggregator exporting all submodules of `Papers.arxiv_2607_14036`. |
| [Automata.lean](Papers/arxiv_2607_14036/Automata.lean) | Edge-set finite state automata (`FiniteStateAutomaton`), regular-language equivalence (`isRegular_iff_exists_finiteStateAutomaton`), and lexicographical/shortlex word-order lemmas. |
| [ShortlexCones.lean](Papers/arxiv_2607_14036/ShortlexCones.lean) | Canonical shortlex representatives (`shortlexRep`), $\mathrm{SL}_G$ (`shortlexLanguage`), $\mathrm{SL}$-cones (`shortlexCone`), the cone automaton (`shortlexConeAutomaton`, `shortlexConeDFA`), and finiteness of cones ↔ regularity (`finite_range_shortlexCone_iff_isRegular`). |
| [WordFellowTravel.lean](Papers/arxiv_2607_14036/WordFellowTravel.lean) | Word vertices (`wordVert`), Cayley walks (`toMulCayleyWalk`), and asynchronous word fellow travelling (`WordsAsyncFellowTravel`) with concatenation and inversion closure. |
| [ShortlexFFTP.lean](Papers/arxiv_2607_14036/ShortlexFFTP.lean) | Quantitative and existential SL-FFTP (`HasSLFFTPWith`, `HasSLFFTP`), `FFTP ⇒ SL-FFTP`, finite shortlex cones under SL-FFTP, regularity of $\mathrm{SL}_G$ (Theorem A), and rational spherical and ball growth series. |
| [CannonGroup.lean](Papers/arxiv_2607_14036/CannonGroup.lean) | Presentation of Cannon's group $G = \langle a, t \mid t^2 = 1,\, a t a t = t a t a \rangle$, semidirect product isomorphism $G \simeq (\mathbb{Z} \times \mathbb{Z}) \rtimes (\mathbb{Z}/2\mathbb{Z})$, layer coordinates, and Lemma 4.1. |
| [CannonGeodesics.lean](Papers/arxiv_2607_14036/CannonGeodesics.lean) | Word-length formula, `#_t` parity invariants, Elder's geodesic classification and regularity (`isRegular_cannonGeodesicLanguage`), and failure of FFTP (`not_hasFFTP_cannonGenSet`). |
| [CannonOrderings.lean](Papers/arxiv_2607_14036/CannonOrderings.lean) | Total orderings on $\{a, a^{-1}, t\}$, explicit shortlex normal forms, and regularity of $\mathrm{SL}_G$ plus finitely many $\mathrm{SL}$-cones for every ordering. |
| [CannonShortlex.lean](Papers/arxiv_2607_14036/CannonShortlex.lean) | Failure of SL-FFTP for $a < t < a^{-1}$ and $a^{-1} < t < a$, positive SL-FFTP ($K = 3$) for the remaining four orderings, full classification `hasSLFFTP_cannonGenSet_iff`, and Theorem B. |

## Source-to-Lean Correspondence

| Source section / theorem | Lean declaration(s) |
|:--- |:--- |
| Definitions 2.1–2.2 (Section 2) | `FiniteStateAutomaton`, `FiniteStateAutomaton.ReachesBy`, `FiniteStateAutomaton.accepts`, `isRegular_iff_exists_finiteStateAutomaton` |
| Definition 2.3 (Section 2) | `list_lex_lt_iff_prefix_or_first_diff`, `list_lex_append_left_iff`, `list_lex_append_right_of_length_eq`, `list_lex_append_of_not_prefix`, `list_exists_eq_append_cons_of_lex_of_length_eq` |
| Notation 2.4 (Section 2) | `isWellOrder_shortlex`, `IsShortlexMinRep`, `shortlexRep`, `shortlexLanguage`, `shortlexLanguageEquiv` |
| Definition 2.5 (Section 2) | `shortlexCone`, `shortlexCone_eq_leftQuotient`, `shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone`, `shortlexCone_mul_eq_of_eq` |
| Lemma 2.6 (Section 2) | `shortlexConeAutomaton`, `shortlexConeAutomaton_accepts`, `shortlexConeDFA`, `shortlexConeDFA_accepts`, `finite_range_shortlexCone_iff_isRegular` |
| Definitions 3.1–3.3 (Section 3) | `SimpleGraph.Walk.AsyncFellowTravels`, `SimpleGraph.HasFFTP`, `Group.HasFFTP`, `WordsAsyncFellowTravel`, `asyncFellowTravels_toMulCayleyWalk_iff` |
| Definition 3.4 (Section 3) | `HasSLFFTPWith`, `HasSLFFTP`, `hasSLFFTP_iff_exists_nat` |
| Lemma 3.5 (Section 3) | `hasSLFFTPWith_of_hasFFTPWith`, `hasSLFFTP_of_hasFFTP` |
| Proposition 3.6 (Section 3) | `HasSLFFTP.finite_range_shortlexCone` |
| Corollary 3.7, Theorem A (Sections 1 & 3) | `HasSLFFTP.isRegular_shortlexLanguage`, `isRegular_shortlexLanguage_of_hasFFTP` |
| Corollary 3.8 (Section 3) | `wordCount_shortlexLanguage_eq_sphericalGrowth`, `intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries`, `isSemiringRational_sphericalGrowthSeries_of_isRegular_shortlexLanguage`, `exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage`, `exists_polynomial_mul_ballGrowthSeries_of_isRegular_shortlexLanguage`, `HasSLFFTP.isSemiringRational_sphericalGrowthSeries`, `HasSLFFTP.exists_polynomial_mul_sphericalGrowthSeries`, `HasSLFFTP.exists_polynomial_mul_ballGrowthSeries` |
| Section 4 (Cannon's group, coordinates & Elder's geodesic theorems) | `CannonGroup`, `CannonGroup.cannonSemiEquiv`, `CannonGroup.cannonCoordsEquiv`, `CannonGroup.wordLength_cannonGenSet_eq`, `CannonGroup.mem_cannonGeodesicLanguage_iff`, `CannonGroup.isRegular_cannonGeodesicLanguage`, `CannonGroup.not_hasFFTP_cannonGenSet` |
| Lemma 4.1 (Section 4) | `CannonGroup.cannon_exponent_game_four`, `CannonGroup.cannon_exponent_game_three` |
| Proposition 4.2 (Section 4) | `CannonGroup.not_hasSLFFTP_cannonOrderATAInv` |
| Remark 4.3 (Section 4) | `CannonGroup.not_hasSLFFTP_cannonOrderAInvTA` |
| Theorem 4.4 (Section 4) | `CannonGroup.shortlexLanguage_cannonGenSet_eq`, `CannonGroup.isRegular_shortlexLanguage_cannonGenSet`, `CannonGroup.finite_range_shortlexCone_cannonGenSet` |
| Proposition 4.5 (Section 4) | `CannonGroup.hasSLFFTPWith_three_cannonOrderAAInvT`, `_AInvAT`, `_TAAInv`, `_TAInvA`, `CannonGroup.hasSLFFTP_cannonOrderAAInvT`, `_AInvAT`, `_TAAInv`, `_TAInvA`, `CannonGroup.hasSLFFTP_cannonGenSet_iff` |
| Theorem B (Section 1) | `CannonGroup.cannonGroup_intro_theorem_b`, `exists_group_not_hasFFTP_some_hasSLFFTP_always_regular` |
