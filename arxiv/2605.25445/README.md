# Cofinal Types of Topological Groups (`arXiv:2605.25445v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xuan Gong and Dekui Peng, *"Cofinal types of topological groups"* (`arXiv:2605.25445v2`, `CofTypeTopG_revised.tex`).

## Axioms

- Every unconditional definition, lemma, proposition, theorem, corollary, claim, and remark in `CofTypeTopG_revised.tex` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- The three results in Section 3 stated in the preprint under Shelah's Strong Hypothesis (Lemma 3.11, Corollary 3.12, and Corollary 3.13, formalized as `cof_fun_nat_finset_of_ssh_cases`, `pointCharacter_freeGroups_of_compact_t2_of_ssh`, and `precompact_nhds_tukeyEquiv_finset_of_ssh` in [`CompactAndSetTheoreticBounds.lean`](Papers/arxiv_2605_25445/CompactAndSetTheoreticBounds.lean)) take Shelah's Strong Hypothesis `Cardinal.ShelahStrongHypothesis` (`∀ λ, ℵ₀ < λ → λ.ord.cof < λ → Cardinal.pseudoPower λ = Order.succ λ`) as an explicit `Prop` hypothesis and depend on one allowlisted `PaperLib` `@[megatheorem]` declaration alongside standard Lean axioms:
  - `Cardinal.shelah_cof_countableSubsetPoset_le_succ_of_ssh` (in `PaperLib.SetTheory.Cardinal.PcfCovering`): Shelah's countable-cofinality PCF covering bound (Shelah 1991; Shelah 1994, *Cardinal Arithmetic*, Ch. II Theorem 5.4 & Conclusion 5.5; Chiș–Ferrer–Hernández–Tsaban 2014, *J. Algebra* 420, Lemma 4.2), from which the full transfinite-induction covering dichotomy `Cardinal.shelah_cof_countableSubsetPoset_of_ssh` is proved in Lean.

## Source & Attribution

- **Title**: *Cofinal types of topological groups*
- **Author(s)**: Xuan Gong, Dekui Peng
- **Copyright**: Copyright © 2026 Xuan Gong, Dekui Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25445v2 (`arXiv:2605.25445v2`, `CofTypeTopG_revised.tex`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes & Conventions

All definitions, lemmas, propositions, theorems, corollaries, and claims of `CofTypeTopG_revised.tex` (`arXiv:2605.25445v2`) are formalized faithfully with no statement discrepancies.

- **Standing topological and uniform conventions**:
  - Section 1.2 of `CofTypeTopG_revised.tex` (line 277) defines a uniformity $\mathcal{U}$ on $X$ to satisfy $\bigcap \mathcal{U} = \Delta$; in Mathlib, where `UniformSpace X` includes unseparated (pseudometric) uniformities, this standing separation axiom is `[T0Space X]` (equivalently `[T2Space X]`). Results that hold without separation (including Lemma 3.1, Theorem 3.8 stated with `Order.cof (uniformity X).RevInclusionPoset ≠ 1`, and the Nickolas–Tkachenko theorems) omit `[T0Space X]`, while results requiring separated uniformities (Lemma 3.9, Corollary 3.13, and `cof_uniformity_ne_one_iff_not_discreteUniformity`) include `[T0Space X]`.
  - Following Engelking (*General Topology*), compact spaces and topological groups in `CharacterSpectrum` are Hausdorff (`[CompactSpace X] [T2Space X]` and `[T2Space G]`).
- **Supplementary ZFC theorems**:
  - `Papers.arxiv_2605_25445.additivity_le_finenessIndex_and_le_cof_ord_cof` and `Papers.arxiv_2605_25445.finenessIndex_finset_aleph_omega0_counterexample` ([`FinenessIndex.lean`](Papers/arxiv_2605_25445/FinenessIndex.lean)) give the auxiliary comparison $\mathrm{add}(P) \le \mathfrak{fi}(P) \le \mathrm{cf}(\mathrm{cof}(P))$ when $\mathrm{cf}(\mathrm{cof}(P)) > \aleph_0$, together with the sharpness witness $P = [\aleph_\omega]^{<\omega}$ when $\mathrm{cf}(\mathrm{cof}(P)) = \aleph_0$.
  - `Papers.arxiv_2605_25445.characterSpectrum_singular_counterexample` ([`FinenessAndPBase.lean`](Papers/arxiv_2605_25445/FinenessAndPBase.lean)) provides a concrete ZFC witness ($P = [\aleph_1]^{<\omega}$, $\kappa = \aleph_\omega$) illustrating the paper's remark (`CofTypeTopG_revised.tex:583–584`) that the converse $\kappa \le_T P \implies \kappa \in \mathrm{Sp}_\chi(P)$ requires $\kappa$ to be regular.
  - `Papers.arxiv_2605_25445.tukeyGe_boundedCardSubsetPoset_of_directed` ([`CompactAndSetTheoreticBounds.lean`](Papers/arxiv_2605_25445/CompactAndSetTheoreticBounds.lean)) provides the universal subset-poset embedding $P \le_T [\kappa]^{<\tau}$ for $\aleph_0 \le \tau \le \mathrm{add}(P) \le \mathrm{cof}(P) \le \kappa$, alongside non-vacuity witnesses (`exists_uncountable_cantorCube_witness`, `exists_nondiscrete_omegaNarrow_uniformPSpace_witness`).

## Module Map

All paper declarations live in namespace `Papers.arxiv_2605_25445`:

- [`Papers/arxiv_2605_25445/FinenessIndex.lean`](Papers/arxiv_2605_25445/FinenessIndex.lean):
  - $\kappa$-fineness and the fineness index $\mathfrak{fi}(P)$ (Definition 2.1, Lemma 2.3, Corollary 2.4, Lemma 2.5, Corollary 2.6; `IsKappaFine`, `finenessIndex`, `isKappaFine_of_tukeyGe`, `finenessIndex_le_of_tukeyGe`, `finenessIndex_eq_additivity_of_gt_aleph0`, `isRegular_finenessIndex`, `finenessIndex_fun_nat_eq_boundingNumber`, `additivity_le_finenessIndex_and_le_cof_ord_cof`, `finenessIndex_finset_aleph_omega0_counterexample`).
  - Countable-power fineness formulas (Proposition 2.13, Proposition 2.14; `finenessIndex_le_fun_nat`, `finenessIndex_tukeyLe_of_fun_nat_tukeyEquiv`, `finenessIndex_fun_nat_cases`).
- [`Papers/arxiv_2605_25445/FinenessAndPBase.lean`](Papers/arxiv_2605_25445/FinenessAndPBase.lean):
  - Tukey calculus properties (Example 1.1; `tukey_calculus_examples`, `tukeyEquiv_of_isCofinal`).
  - $P$-bases, character and pseudocharacter bounds, regular-cardinal and Boolean group realizations, and character spectrum $\mathrm{Sp}_\chi(P)$ (Theorem 2.7, Proposition 2.8, Proposition 2.9, Proposition 2.11, Question 2.10 $\leftrightarrow$ Question 2.12; `HasPBase`, `character_bounds_of_hasPBase`, `pseudocharacter_bounds_of_hasPBase`, `exists_group_nhds_tukeyEquiv_of_isRegular`, `exists_omega_omega_base_group_character_eq_boundingNumber`, `exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter`, `CharacterSpectrum`, `characterSpectrum_subset_Icc`, `mem_characterSpectrum_iff_exists_tukeyLe`, `mem_characterSpectrum_iff_tukeyLe_of_isRegular`, `finenessIndex_mem_characterSpectrum_iff`, `characterSpectrum_singular_counterexample`).
- [`Papers/arxiv_2605_25445/UniformCoveringTrees.lean`](Papers/arxiv_2605_25445/UniformCoveringTrees.lean):
  - Uniform covering trees (Definition 3.5; `IsUniformCover`, `UniformCoveringTree`) and word neighborhoods (`wordNeighborhood`, `UniformCoveringTree.wordSet`, `seqProductNeighborhood`).
  - Nickolas–Tkachenko local neighborhood base theorem (Theorem 3.6) for the free uniform topological group $F(X, \mathcal{U})$ (`isLocalBase_one_freeUniformTopologicalGroup`).
- [`Papers/arxiv_2605_25445/FreeUniformAbelian.lean`](Papers/arxiv_2605_25445/FreeUniformAbelian.lean):
  - Bounded uniformly continuous pseudometrics $\mathcal{P}(X, \mathcal{U})$ (`UniformPseudometric`, with scoped order/lattice instances).
  - Gartside–Nickolas–Tkachenko equivalence $\mathcal{N}_0(A(X, \mathcal{U})) =_T \mathcal{U}^\omega =_T \mathcal{P}(X, \mathcal{U})$ (Lemma 3.1; `freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow`, `freeUniformAbelian_nhds_zero_tukeyEquiv_uniformPseudometric`) and all four cases of the fineness index of $A(X, \mathcal{U})$ (Corollary 3.2; `finenessIndex_freeUniformAbelian_cases`).
- [`Papers/arxiv_2605_25445/PrecompactUniformWeight.lean`](Papers/arxiv_2605_25445/PrecompactUniformWeight.lean):
  - Precompact uniform spaces (`IsPrecompactUniformSpace`), equality of uniform weight and topological weight for compact Hausdorff spaces (`uniformCharacter_eq_topologicalWeight_of_compact_t2`), and the Feng–Gartside equivalence $\mathcal{U} =_T [\tau]^{<\omega}$ (Lemma 3.9; `uniformity_tukeyEquiv_finset_of_precompact`).
- [`Papers/arxiv_2605_25445/FreeUniformGroupTukey.lean`](Papers/arxiv_2605_25445/FreeUniformGroupTukey.lean):
  - $\tau$-precompact uniform spaces (Definition 3.7) and separated non-discrete uniformities (`IsTauPrecompactUniformSpace`, `cof_uniformity_ne_one_iff_not_discreteUniformity`).
  - Uniform-cover poset $\Gamma$ (`UniformCoverPoset`, with scoped order/inhabited instances), Claim 1 (`claim_c0_uniformCoverPoset_tukeyEquiv_uniformity`), neat-tree local base Claim 2 (`claim_c2_exists_neatTree_localBase`), and the main theorem $\mathcal{N}_e(F(X, \mathcal{U})) =_T \mathcal{U}^\omega$ (Theorem 3.8; `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow`, `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_not_discreteUniformity`).
  - Nickolas–Tkachenko countable-base character bound and Tukey equivalence (Theorem 3.3; `pointCharacter_freeUniformTopologicalGroup_le_dominatingNumber`, `nickolas_tkachenko_freeUniformTopologicalGroup_nhds_one_tukeyEquiv`).
- [`Papers/arxiv_2605_25445/CompactAndSetTheoreticBounds.lean`](Papers/arxiv_2605_25445/CompactAndSetTheoreticBounds.lean):
  - Compact Hausdorff corollary $\mathcal{N}_e(F(X)) =_T \mathcal{N}_0(A(X)) =_T ([\tau]^{<\omega})^\omega$ (Corollary 3.10; `markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`, `freeAbelianTopologicalGroup_nhds_zero_tukeyEquiv_of_compact_t2`, `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`, `freeUniformAbelian_nhds_zero_tukeyEquiv_of_compact_t2`).
  - Cofinality of $([\tau]^{<\omega})^\omega$, character of $F(X)$ and $A(X)$, and Tukey collapse to $[\tau]^{<\omega}$ under `Cardinal.ShelahStrongHypothesis` (Lemma 3.11, Corollary 3.12, Corollary 3.13; `cof_fun_nat_finset_of_ssh_cases`, `pointCharacter_freeGroups_of_compact_t2_of_ssh`, `precompact_nhds_tukeyEquiv_finset_of_ssh`).
  - $\omega$-narrow uniform $P$-space corollaries (Corollary 3.14; `omegaNarrow_uniformPSpace_nhds_tukeyEquiv`, `omegaNarrow_countableInter_nhds_tukeyEquiv`).
  - Non-equivalence $([\tau]^{<\omega})^\omega \not\le_T \omega^\omega \times [\tau]^{<\omega_1}$ (Remark 3.15, Claim 3; `claim_countub`, `fun_nat_finset_not_tukeyLe_prod_countableSubsetPoset`, `markovFreeTopologicalGroup_nhds_one_not_tukeyEquiv_prod_countableSubsetPoset`, `prod_countableSubsetPoset_tukeyLe_fun_nat_finset`).
  - Supplementary universal subset-poset embedding $P \le_T [\kappa]^{<\tau}$ (`tukeyGe_boundedCardSubsetPoset_of_directed`) and intended-domain non-vacuity witnesses (`exists_uncountable_cantorCube_witness`, `exists_nondiscrete_omegaNarrow_uniformPSpace_witness`).

### Supporting Reusable Library Modules

- [`PaperLib/Order/Filter/RevInclusionDedekind.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Filter/RevInclusionDedekind.lean): Dedekind completeness of `(f : Filter α).RevInclusionPoset` and antitone set-indexed characterizations of Tukey dominance.
- [`PaperLib/Order/Filter/Tukey/Additivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Filter/Tukey/Additivity.lean): cardinal additivity `Order.additivity`, standard Tukey calculus laws, eventual domination `Order.ModFiniteNatSeq`, bounding and dominating numbers $\mathfrak{b}$ and $\mathfrak{d}$, and bounded-cardinality subset posets `Order.BoundedCardSubsetPoset`.
- [`PaperLib/SetTheory/Cardinal/PseudoPower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/Cardinal/PseudoPower.lean): true cofinality `Cardinal.IsTrueCofinality`, pseudo-power `Cardinal.pseudoPower`, and Shelah's Strong Hypothesis `Cardinal.ShelahStrongHypothesis`.
- [`PaperLib/SetTheory/Cardinal/PcfCovering.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/Cardinal/PcfCovering.lean): Shelah's PCF covering bound `Cardinal.shelah_cof_countableSubsetPoset_le_succ_of_ssh`, transfinite-induction covering dichotomy `Cardinal.shelah_cof_countableSubsetPoset_of_ssh`, and $\mathrm{ZFC}$ base cases and $\aleph_\omega$ sharpness lower bounds under standard Lean axioms.
- [`PaperLib/Topology/Algebra/Group/FreeUniformTopological.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/Group/FreeUniformTopological.lean): free uniform topological groups `UniformSpace.FreeUniformTopologicalGroup` and `UniformSpace.FreeUniformAbelianTopologicalGroup`, fine uniformity `TopologicalSpace.fineUniformity`, and topological group isomorphisms with Markov's free topological groups over completely regular spaces.
