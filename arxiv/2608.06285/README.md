# Basic zero-dimensional spaces: a unifying framework for continuity and openness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Basic zero-dimensional spaces: a unifying framework for continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Basic zero-dimensional spaces: a unifying framework for continuity and openness*
- **Author(s)**: João Areias, Jorge Picado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.06285 (`arXiv:2608.06285v1`); arXiv math.GN (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, remark, note, and example from `Basic_Zero_Spaces.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms (with counterexamples and sharp repairs for three localized discrepancies in auxiliary examples, notes, and remarks; see [Formalization Notes](#formalization-notes)).

## Module Map

### Supporting Library Modules (`PaperLib`)

- `PaperLib.Order.CompleteLattice.CoframeHom`: Coframe homomorphisms (`CoframeHom`, `CoframeHomClass`), closure operators and closure systems (`Order.ClosureSystem`), topological closure systems, generated closure systems (Section 2.2, Propositions 2.2.1–2.2.2), and the `CompleteDistribLattice` special case (`Order.CompleteDistribLattice.sInfFinSupSubcoframe`).
- `PaperLib.Order.Heyting.Semilattice`: Heyting semilattices (`HeytingSemilattice`), open and closed sets (`openSet`, `closedSet`), principal ideals (`Ideal`, `closedIdeal`, `openIdeal`), continuous maps (`IsContinuous`), nuclear ranges (`IsNuclearRange`), open nuclei (`openNucleus`), and the characterization of generalized Heyting algebras and nuclear images (Sections 2.3–2.4, Propositions 2.3.1 and 2.4.1–2.4.4).

### Paper Modules (`Papers.arxiv_2608_06285`)

- `Papers.arxiv_2608_06285.Basic`: Erné's coframe construction `T = Λ ℧^𝔣 M` and binary join formula (2.6.1) in any distributive complete lattice (`finSupSet`, `sInfFinSupClosureSet`, `sInfFinSupSubcoframe`, `coe_sup_sInf_eq_biInf`, `coe_sup_iInf_eq_biInf`; Section 2.6, Proposition 2.6.1), basic zero-dimensional spaces (`B0Space`), the coframe structure on basic domains (`B0Space.instCoframe`), basic continuous maps (`BasicContinuousMap`), and the category `B0ds` (Section 3, Definitions 3.1 & 3.3, Propositions 3.2 & 3.4).
- `Papers.arxiv_2608_06285.Examples`: Topological characterization of basic continuity (Proposition 3.5), generation from subbases (Proposition 3.6), constructions from locales, zero-dimensional topological spaces, grounded closure spaces, measurable spaces, and preorders (Examples 3.7), plus counterexamples for non-grounded closure systems and poset right-adjoint embeddings.
- `Papers.arxiv_2608_06285.Images`: Basic closure (`basicClosure`), direct image `basicImage` (`f_→`), subbasis approximation (Lemma 4.1), preservation of arbitrary joins and Galois connection `basicImage ⊣ basicPreimage` (Proposition 4.2), and preimage formula (Proposition 4.3).
- `Papers.arxiv_2608_06285.ContinuousAndHeyting`: Characterization of basic continuity via preimages (Theorem 5.1), the coframe homomorphism `basicPreimageHom` (Theorem 6.1) and complement preservation (Corollary 6.2), and the b0-space structure on Heyting semilattices (Section 7, Propositions 7.1, 7.3, 7.5, 7.7, Theorem 7.4, Corollary 7.6, Remark 7.8).
- `Papers.arxiv_2608_06285.OpenMaps`: Basic open maps `IsBasicOpen` (Section 8), comparison with $T_D$ spaces (Note 8.1(1)), residuation calculus (Remark 8.2), Frobenius identity (Lemma 8.3), adjointness characterizations (Theorem 8.4, Proposition 8.6), and the 8-element / 4-element Boolean algebra example (Remark 8.5).
- `Papers.arxiv_2608_06285.DualityAndClosedMaps`: Basic closed maps `IsBasicClosed` (Section 10, Remark 10.1(1)), the involutive self-duality functor on `B0ds` (Lemma 10.2), the dual characterization of basic closed maps (Theorem 10.3), the duality principle (Proposition 10.4), and separation of open/closed preimage preservation (Note 10.5).
- `Papers.arxiv_2608_06285.HeytingOpenAndClosed`: Open maps and the Joyal–Tierney theorem for Heyting semilattices and locales (Note 8.1(2), Section 9, Theorems 9.1 & 9.3, Lemma 9.2), and closed maps between Heyting lattices (Remark 10.1(2), Section 11, Theorem 11.1).

## Formalization Notes

- **Groundedness hypothesis in Examples 3.7(2), Note 8.1(1), and Remark 10.1(1) (`Basic_Zero_Spaces.tex:548-550, 860-865, 1141-1144`)**: Examples 3.7(2) constructs the b0-space `(X, 𝒞, Ω ℧^𝔣 {C ∪ (X \ D) | C, D ∈ 𝒞})` by invoking Proposition 3.6 (`Basic_Zero_Spaces.tex:536-540`), which requires `∅ ∈ 𝒞`. Without `∅ ∈ 𝒞`, `{true}` fails to have a complement in `Ω ℧^𝔣 {C ∪ Dᶜ | C, D ∈ 𝒞}` for `𝒞 = {{true}, Set.univ}` on `Bool` (`Papers.arxiv_2608_06285.exists_closureSystem_not_b0Space_of_not_empty_mem`). Accordingly, `B0Space.ofClosureSystem`, `isBasicContinuous_ofClosureSystem_iff`, `BasicContinuousMap.ofClosureContinuous`, `isBasicOpen_ofClosureSystem_iff`, and `isBasicClosed_ofClosureSystem_iff` carry the explicit groundedness hypothesis `∅ ∈ 𝒞` (which holds automatically on any $T_D$-closure system by `Papers.arxiv_2608_06285.IsTDClosureSystem.empty_mem`, so it is only genuinely restrictive on the non-$T_D$ domain `𝒞₁`).
- **Poset embedding in Examples 3.7(3) (`Basic_Zero_Spaces.tex:552-555`)**: The text states that the category of posets and right adjoint maps is fully embeddable in `B0ds` using the same generated-closure-system construction as Examples 3.7(2). Equipping a preorder/poset with its upper sets (`B0Space.ofPreorder`) instead yields a full embedding of preorders/posets and **monotone** maps (`Papers.arxiv_2608_06285.isBasicContinuous_ofPreorder_iff`, `BasicContinuousMap.ofMonotone`), while `BasicContinuousMap.ofRightAdjoint` is faithful but not full (`Papers.arxiv_2608_06285.exists_basicContinuous_ofPreorder_not_rightAdjoint`). More generally, no Proposition 3.6 construction can embed posets and right adjoint maps fully into `B0ds`, because every constant map is basic continuous by Proposition 3.5 (`Papers.arxiv_2608_06285.exists_basicContinuous_ofGenerated_not_rightAdjoint`).
- **Left adjoint in Remark 8.5 (`Basic_Zero_Spaces.tex:956-1025`)**: The example `counterexampleMap : B₁ → B₂` is indeed basic open (`counterexampleMap_isBasicOpen`), `B₁` fails `Λ^𝔣 𝒪(B₁) = 𝒪(B₁)` (`counterexample_not_iInf_opens_closed`), and `g_→[↓b] = ↓y ∉ 𝒪^𝔣(B₂)` while `↓b ∈ 𝒪^𝔣(B₁)` (`counterexample_not_finOpen_preserved`), confirming that the construction `U ↦ g_→[U]` from the `⇒` proof of Theorem 8.4 (`Basic_Zero_Spaces.tex:926-935`) fails to restrict to `𝒪^𝔣(B₁) → 𝒪^𝔣(B₂)`. However, the literal claim in `Basic_Zero_Spaces.tex:1024` that `g_←^{𝔣𝔬}` admits no left adjoint `h` satisfying conditions (1) and (2) of Theorem 8.4 is false: `Papers.arxiv_2608_06285.counterexample_exists_leftAdjoint_finOpenPreimage` constructs an explicit left adjoint `h : counterexampleSpace₁.finGenOpens → counterexampleSpace₂.finGenOpens` satisfying both (1) and (2). (The `⇐` proof of Theorem 8.4 only forces `g_→[U] = h[U]` on `𝒪(B₁)`, not on `𝒪^𝔣(B₁)`.)

