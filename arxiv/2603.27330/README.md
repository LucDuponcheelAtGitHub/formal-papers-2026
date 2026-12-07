# Continuity and Openness of Maps on Locales by Way of Galois Adjunctions (`arXiv:2603.27330v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Continuity and openness of maps on locales by way of Galois adjunctions*
- **Author(s)**: João Areias, Jorge Picado
- **Copyright**: Copyright © 2026 João Areias, Jorge Picado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27330 (`arXiv:2603.27330v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–6 of `LocalicViaAdjunctions.tex` (`arXiv:2603.27330v1`). Every theorem and counterexample is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`SublocaleOperators.lean`](Papers/arxiv_2603_27330/SublocaleOperators.lean) | Sections 1–2, 3.1–3.2 | Classical topological closed-set adjunction (`continuous_iff_galoisConnection_closed`), complete lattice `MeetSubset L` (`𝔐(L)`) and `meetClosure`, coframe join formula `(2.4.1)` (`mem_sSup_sublocale_iff`), closed/open sublocale posets (`ClosedSublocales`, `OpenSublocales`), subset closure `setClosure` and interior `setInterior` (Proposition 3.2.1), coframe difference laws, `PreservesAllInf`, `IsLocalicMap` characterization (`isLocalicMap_iff_preservesAllInf_and_L1_L2`), Propositions 2.6.1–2.6.2, `localicImage` / `localicPreimage` adjunction and `(2.7.1)`, Lemma 3.2.2 (`meetSubsetImage_gc_meetSubsetPreimage`). |
| [`GaloisAdjunctions.lean`](Papers/arxiv_2603_27330/GaloisAdjunctions.lean) | Section 3 (3.1–3.4) | Type I adjunction `(f_𝔠^→, f_𝔠^←)` characterizing meet preservation (Remark 3.1.1, Lemma 3.1.2, Proposition 3.1.3, Corollary 3.1.4, Theorem 3.1.5); Type II adjunction `(f_𝔬^←, f_𝔬^→)` characterizing localic maps (Lemma 3.2.3, Propositions 3.2.4–3.2.5, Remark 3.2.6, Theorem 3.2.7, Corollary 3.2.8); Type III adjunction `(f_𝔬^⇒, f_𝔬^←)` characterizing openness (Lemma 3.3.1, Theorem 3.3.2, Corollary 3.3.3); Type IV adjunction `(f_𝔠^←, f_𝔠^⇒)` characterizing open localic maps (Remark 3.4.1, Lemma 3.4.2, Theorem 3.4.3, Corollary 3.4.4). |
| [`OpenLocalicMaps.lean`](Papers/arxiv_2603_27330/OpenLocalicMaps.lean) | Section 4 | Lemma 4.1 (`localicImage_openSublocale_inf_openSublocale_leftAdjoint`), Theorem 4.2 Joyal–Tierney open mapping theorem (`joyal_tierney_open_mapping_tfae`), Remarks 4.3 on smallest open factorizations (`galoisConnection_leftAdjoint_iff_forall_exists_least_open_factor`) and subfit locales (`isOpenMap_iff_preservesAllInf_leftAdjoint_of_isSubfitFrame`), and Proposition 4.4 (`leastSublocaleContaining_leftAdjoint_image_le_localicPreimage`). |
| [`PreimageCommutativity.lean`](Papers/arxiv_2603_27330/PreimageCommutativity.lean) | Section 5 | Containment laws `(C1)`–`(C2)`, Proposition 5.1 (`isOpenMap_iff_setInterior_localicPreimage_meetSubset`), Corollary 5.2 (`isOpenMap_iff_commutes_setInterior_localicPreimage`, `commutes_setClosure_localicPreimage_of_isOpenMap`), Remarks 5.3 weak openness hierarchy (`IsSubOpen`, `IsHereditarilySkeletal`, `IsNearlyOpen`, `IsSkeletal`), Johnstone's Heyting characterization, Booleanization counterexample (`not_isOpenMap_booleanizationEmbedding_cofinite_nat`), supremum formula, Lemma 5.4, Proposition 5.5, Proposition 5.6 (`isHereditarilySkeletal_tfae`), and Remark 5.7 on the dissolution locale functor (`DissolutionFrame`, `dissolvingMap`). |
| [`ImageCommutativity.lean`](Papers/arxiv_2603_27330/ImageCommutativity.lean) | Section 6 | Four-way characterization of closed meet-preserving maps (`isClosedMap_tfae_of_preservesAllInf`), Lemmas 6.1–6.2, Proposition 6.3 (`setClosure_image_subset_tfae`), Corollaries 6.4–6.5, Proposition 6.6 (`isOpenMap_iff_forall_image_setInterior_subset`), and concrete witnesses on `Fin 3`. |
