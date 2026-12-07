# Inclusion graph of annihilators in a commutative ring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Inclusion graph of annihilators in a commutative ring* by Hana Safari, Farzad Shaveisi, and Reza Nikandish (`arXiv:2606.15498v1`, `InclusionGraph-Annihilators.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`).

### 1. Nonzero zero-divisor statement and ACC hypothesis in Theorem 2.2 (`InclusionGraph-Annihilators.tex`, Section 2, lines 186–195)

- **Source statement**: On lines 186–189, Theorem 2.2 states that if $\mathrm{diam}(\Gamma'(R)) \le 2$, then there exists $x \in Z(R)$ such that $Z(\mathrm{ann}_R(x)) = Z(R)$, whereas the proof (lines 190–195) constructs a nonzero element $x \in Z(R)^*$ by terminating an ascending chain of annihilators.
- **Note & Lean verification**: Literally for $x \in Z(R)$, the conclusion holds in any nontrivial commutative ring at $x = 0$ (formalized in `Papers.arxiv_2606_15498.exists_zeroDivisor_moduleZeroDivisors_elemAnn_eq`). For the intended $x \in Z(R)^*$ claim, `Papers/arxiv_2606_15498/ConnectednessAndDiameter.lean` establishes existence unconditionally for non-reduced rings (`exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_not_isReduced`) and under the ascending chain condition on $\Sigma$ (`exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq` with `WellFoundedGT (annihilatorIdealSet R)`, and `exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq_of_isNoetherianRing` with `[IsNoetherianRing R]`).

### 2. Diameter of `Γ'(ℤ₄ × ℤ₄)` in Example 2.1 (`InclusionGraph-Annihilators.tex`, Section 2, lines 198–201)

- **Source claim**: On lines 198–201, the paper states that for $R = \mathbb{Z}_4 \times \mathbb{Z}_4$ and $x = (2, 2)$, one has $Z(\mathrm{ann}_R(x)) = Z(R)$ and $\mathrm{diam}(\Gamma'(R)) = 4$.
- **Note**: While $Z(\mathrm{ann}_R((2, 2))) = Z(R)$ holds and $\mathrm{diam}(\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)) > 2$ (so the example still refutes the converse of Theorem 2.2), the exact diameter of $\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)$ is $3$, not $4$. Every vertex $(a, b) \in Z(\mathbb{Z}_4 \times \mathbb{Z}_4)^*$ satisfies $2 a = 0$ or $2 b = 0$; any pair with a shared annihilated coordinate has distance at most $2$ via $(2, 1)$ or $(1, 2)$, and opposite-side pairs connect in at most $3$ steps (via $(0, 2)$, $(2, 0)$, $(2, 2)$, or $(2, 1) - (2, 0)$), while $\mathrm{dist}((0, 1), (1, 0)) = 3$.
- **Lean verification & repair**:
  - `Papers.arxiv_2606_15498.moduleZeroDivisors_elemAnn_two_two_zmod4_prod` (`Papers/arxiv_2606_15498/ConnectednessAndDiameter.lean`) verifies $Z(\mathrm{ann}_R((2, 2))) = Z(R)$.
  - `Papers.arxiv_2606_15498.ediam_inclusionAnnGraph_zmod4_prod`, `diam_inclusionAnnGraph_zmod4_prod`, `diam_inclusionAnnGraph_zmod4_prod_ne_four`, and `not_ediam_inclusionAnnGraph_zmod4_prod_le_two` establish $\mathrm{diam}(\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)) = 3 \neq 4$ and $\neg(\mathrm{ediam}(\Gamma'(\mathbb{Z}_4 \times \mathbb{Z}_4)) \le 2)$.

### 3. Existence of point-annihilator associated primes in Theorem 4.3 part `(2)` (`InclusionGraph-Annihilators.tex`, Section 4, lines 444–455)

- **Source claim**: On lines 444–455 (Section 4, Theorem 4.3 part `(2)`), the paper claims that if $R$ is a non-reduced commutative ring and $\Gamma'(R)$ is a complete graph, then $\mathrm{Ass}(R) \neq \emptyset$. In the proof (line 454), it argues that comparability of every pair in $\Sigma = \{\mathrm{ann}_R(x) \mid x \in Z(R)^*\}$ together with $Z(R) = \bigcup_{x \in Z(R)^*} \mathrm{ann}_R(x)$ implies $Z(R) = \mathrm{ann}_R(a)$ for some $a \in Z(R)^*$.
- **Note**: A chain of ideals $\Sigma$ need not contain its union $Z(R)$ without an ascending chain condition (ACC) on $\Sigma$ (e.g., Noetherianity). Concretely, in the non-Noetherian ring $R = \mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$:
  - $R$ is non-reduced ($(t^{1/2})^2 = 0$, $t^{1/2} \neq 0$);
  - $\Gamma'(R)$ is complete because $\mathrm{ann}_R(x) = \{r \in R \mid v(r) + v(x) \ge 1\}$ forms a strictly increasing chain of ideals indexed by minimal valuation $v(x) \in (0, 1)$;
  - yet $Z(R) = \mathfrak{m} = \{r \in R \mid v(r) > 0\}$ cannot equal $\mathrm{ann}_R(x)$ for any $x \in Z(R)^*$, and no point annihilator $\mathrm{ann}_R(x)$ is prime (for $v(x) \in (0, 1)$, $t^{(1 - v(x))/2} \notin \mathrm{ann}_R(x)$ has square in $\mathrm{ann}_R(x)$), so `pointAssociatedPrimes R = ∅`.
- **Lean verification & repair**:
  - `Papers.arxiv_2606_15498.NonReducedChainCounterexample`, `not_isReduced_nonReducedChainCounterexample`, `inclusionAnnGraph_nonReducedChainCounterexample_eq_top`, and `pointAssociatedPrimes_nonReducedChainCounterexample_eq_empty` (`Papers/arxiv_2606_15498/CompleteChainCounterexample.lean`) verify the counterexample. (Mathlib's radical-based `associatedPrimes R R` is nevertheless nonempty here, proved in `associatedPrimes_nonReducedChainCounterexample_nonempty`.)
  - `Papers.arxiv_2606_15498.nonempty_pointAssociatedPrimes_of_complete_of_wellFoundedGT` and `nonempty_pointAssociatedPrimes_of_complete_of_isNoetherianRing` (`Papers/arxiv_2606_15498/CompleteGraphs.lean`) prove $\mathrm{Ass}(R) \neq \emptyset$ under ACC on $\Sigma$ or `[IsNoetherianRing R]`.

### 4. Missing non-reduced hypothesis in Theorem 4.5 part `(3)` (`InclusionGraph-Annihilators.tex`, Section 4, lines 489–511)

- **Source claim**: On lines 489–499, for a commutative ring $R$ with $|\Sigma| = 2$, Theorem 4.5 claims four-way equivalence of:
  1. $\mathrm{ann}_R(Z(R))$ is a prime ideal of $R$;
  2. $\Gamma'(R) = K_{|Z(R)^*|}$ and $\overline{AG(R)} = \overline{K}_{|\mathrm{ann}_R(Z(R))^*|} \cup K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$;
  3. $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$ and $|Z(R)| = \infty$;
  4. $R$ is non-reduced and $\Sigma = \mathrm{Ass}(R)$.
- **Note**: The proof of `(3) => (4)` on line 506 explicitly uses the assumption "$R$ is a non-reduced ring", which was omitted from statement `(3)` on line 496. Without `¬ IsReduced R`, condition `(3)` does not imply `(1)`, `(2)`, or `(4)`: on $R = \mathbb{Q} \times \mathbb{Q}$, we have $|\Sigma| = 2$ (generated by $\mathbb{Q} \times \{0\}$ and $\{0\} \times \mathbb{Q}$), $\mathrm{ann}_R(Z(R)) = (0) = \mathrm{Nil}(R)$, and $|Z(R)| = \infty$, whereas $R$ is reduced, $(0)$ is not prime, and $\Gamma'(\mathbb{Q} \times \mathbb{Q})$ is not complete.
- **Lean verification & repair**:
  - `Papers.arxiv_2606_15498.annihilatorIdealSet_rat_prod_card`, `setAnn_zeroDivisors_rat_prod_eq_nilradical`, `infinite_zeroDivisors_rat_prod`, `not_isPrime_setAnn_zeroDivisors_rat_prod`, `inclusionAnnGraph_rat_prod_ne_top`, and `isReduced_rat_prod` (`Papers/arxiv_2606_15498/TwoAnnihilatorIdeals.lean`) verify the counterexample on $\mathbb{Q} \times \mathbb{Q}$.
  - `Papers.arxiv_2606_15498.tfae_of_enatCard_annihilatorIdealSet_eq_two` formalizes the repaired four-way `List.TFAE` with `¬ IsReduced R` restored to `(3)`, and `tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two` proves the unconditional three-way equivalence `(1) ↔ (2) ↔ (4)`.

### 5. Disjoint union vs. graph join notation in Section 4, Example 4.1 (`InclusionGraph-Annihilators.tex`, line 523)

- **Source statement**: On line 523, for $R = \mathbb{Z}_2[X, Y] / (XY, X^2)$, part `(2)` writes $\overline{AG(R)} = \overline{K}_{|\mathrm{ann}_R(Z(R))^*|} + K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$, whereas Theorem 4.5 part `(2)` (lines 494 and 502) writes the same decomposition using $\cup$.
- **Clarification and Lean verification**: In Theorem 4.5, `+` / $\cup$ denotes the disjoint union `⊕g` of the null graph on $\mathrm{ann}_R(Z(R))^*$ and the complete graph on $Z(R) \setminus \mathrm{ann}_R(Z(R))$, rather than the graph join (`SimpleGraph.join`, also commonly denoted `+` in graph theory). `Papers.arxiv_2606_15498.complAnnihilatorGraphEx47RingIso` (`Papers/arxiv_2606_15498/Example47.lean`) proves the isomorphism to the disjoint union `(⊥ : SimpleGraph ...) ⊕g (⊤ : SimpleGraph ...)`, while `not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join` proves that `(annihilatorGraph ex47Ring)ᶜ` is not isomorphic to `(⊥ : SimpleGraph ...).join (⊤ : SimpleGraph ...)`.

## Source & Attribution

- **Title**: *Inclusion graph of annihilators in a commutative ring*
- **Author(s)**: Hana Safari, Farzad Shaveisi, Reza Nikandish
- **Copyright**: Copyright © 2026 Hana Safari, Farzad Shaveisi, Reza Nikandish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15498 (`arXiv:2606.15498v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and concrete examples in Sections 1–4 of `arXiv:2606.15498v1` (excluding only Section 5 open-ended future research suggestions) are formalized in `namespace Papers.arxiv_2606_15498` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no `sorry`s.

Where statements in `arXiv:2606.15498v1` require correction or tacit hypotheses (see `## Formalization Notes`), we formalize both the literal behavior / explicit counterexamples on genuine rings and the sharp corrected theorems:
- **Section 2, Theorem 2.2**: literal $Z(\mathrm{ann}_R(x)) = Z(R)$ for $x \in Z(R)$ holds trivially at $x = 0$, while existence for $x \in Z(R)^*$ holds unconditionally when $R$ is non-reduced and under ascending chain condition (`WellFoundedGT (annihilatorIdealSet R)` or `[IsNoetherianRing R]`) in general.
- **Section 2, Example 2.1**: `ZMod 4 × ZMod 4` has $\mathrm{diam}(\Gamma'(R)) = 3$ (proved equal to `3` and `≠ 4`), still exceeding `2` and giving a counterexample to the converse of Theorem 2.2.
- **Section 4, Theorem 4.3 part `(2)`**: the non-Noetherian quotient `NonReducedChainCounterexample` ($\mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$) is non-reduced with complete $\Gamma'(R)$ and `pointAssociatedPrimes R = ∅`; adjusted formulations are proved under `WellFoundedGT (annihilatorIdealSet R)` / `[IsNoetherianRing R]`, alongside nonemptiness of Mathlib's radical-based `associatedPrimes R R`.
- **Section 4, Theorem 4.5 part `(3)`**: `ℚ × ℚ` satisfies $|\Sigma| = 2$, $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$, and $|Z(R)| = \infty$ while failing parts `(1)`, `(2)`, and `(4)`; the four-way equivalence holds once `¬ IsReduced R` is included in part `(3)`, and `(1) ↔ (2) ↔ (4)` holds unconditionally.
- **Section 4, Example 4.1**: on $\mathbb{Z}_2[X, Y] / (X Y, X^2)$, `+` in the complement decomposition of $AG(R)$ is formalized as disjoint union `⊕g` (matching Theorem 4.5), with an explicit disproof for graph join `SimpleGraph.join`.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers.arxiv_2606_15498.Defs`](Papers/arxiv_2606_15498/Defs.lean) | Sec. 1–4 shared defs & algebraic lemmas | `elemAnn`, `setAnn`, `moduleZeroDivisors`, `inclusionAnnGraph`, `annihilatorGraph`, `annihilatorIdealSet`, `pointAssociatedPrimes`, `maximalIdeals`, `inclusionAnnGraphIso`, `annihilatorGraphIso`, `complAnnihilatorGraphIso`, `iUnion_minimalPrimes_eq_zeroDivisors`, `finite_of_finite_zeroDivisors`, `exists_prod_of_not_isIndecomposableRing`, `equiv_zmod4_or_quotientSpanXSq_of_nonZeroZeroDivisors_eq_singleton` |
| [`Papers.arxiv_2606_15498.ConnectednessAndDiameter`](Papers/arxiv_2606_15498/ConnectednessAndDiameter.lean) | Sec. 2: Thms 2.1, 2.2, Ex. 2.1 (`ℤ₄×ℤ₄`), Thm 2.3 | `not_preconnected_inclusionAnnGraph_iff`, `not_connected_inclusionAnnGraph_iff`, `ediam_inclusionAnnGraph_le_four`, `diam_inclusionAnnGraph_le_four`, `exists_nonZeroZeroDivisor_moduleZeroDivisors_elemAnn_eq`, `moduleZeroDivisors_elemAnn_two_two_zmod4_prod`, `diam_inclusionAnnGraph_zmod4_prod`, `ediam_inclusionAnnGraph_le_two_iff`, `diam_inclusionAnnGraph_le_two_iff` |
| [`Papers.arxiv_2606_15498.Girth`](Papers/arxiv_2606_15498/Girth.lean) | Sec. 2: Thm 2.4, Cor. 2.1 | `inclusionAnnGraphZMod2CubeIso`, `egirth_inclusionAnnGraph_mem`, `girth_inclusionAnnGraph_mem`, `egirth_inclusionAnnGraph_eq_six_iff`, `egirth_inclusionAnnGraph_eq_top_iff`, `egirth_inclusionAnnGraph_eq_three_iff` |
| [`Papers.arxiv_2606_15498.IdenticalComplement`](Papers/arxiv_2606_15498/IdenticalComplement.lean) | Sec. 3: Ex. 3.1, Lem. 3.1, Thms 3.1 & 3.2, Cor. 3.1 | `annihilatorGraph_adj_iff_span_inf_ne_bot`, `compl_annihilatorGraph_le_inclusionAnnGraph`, `annihilatorGraph_induce_nilradical_eq_top`, `inclusionAnnGraph_zmod2_prod_zmod4_ne_compl`, `inclusionAnnGraphZMod2CubeCycleIso`, `inclusionAnnGraph_eq_compl_annihilatorGraph_of_isReduced`, `inclusionAnnGraph_eq_compl_annihilatorGraph_iff_of_not_isReduced`, `isIndecomposableRing_of_eq_compl`, `equiv_zmod4_or_quotientSpanXSq_of_isArtinianRing`, `elemAnn_sq_eq_elemAnn_cube_of_eq_compl`, `encard_maximalIdeals_inter_pointAssociatedPrimes_eq_one`, `equiv_zmod4_or_quotientSpanXSq_of_isLocalRing`, `nilradical_eq_pair_of_isEssential_elemAnn` |
| [`Papers.arxiv_2606_15498.CompleteGraphs`](Papers/arxiv_2606_15498/CompleteGraphs.lean) | Sec. 4: Thms 4.1, 4.2, 4.3, 4.4, Lem. 4.1 | `isEssential_elemAnn_of_isNilpotent`, `not_compl_annihilatorGraph_adj_of_isEssential`, `inclusionAnnGraph_ne_top_of_isReduced`, `tfae_star_annihilatorGraph_of_not_isReduced`, `isIndecomposableRing_of_complete_of_not_isReduced`, `nonempty_pointAssociatedPrimes_of_complete_of_wellFoundedGT`, `nonempty_pointAssociatedPrimes_of_complete_of_isNoetherianRing`, `inclusionAnnGraph_eq_top_iff_isChain` |
| [`Papers.arxiv_2606_15498.CompleteChainCounterexample`](Papers/arxiv_2606_15498/CompleteChainCounterexample.lean) | Sec. 4: Counterexample to Thm 4.3 `(2)` | `NonReducedChainCounterexample`, `not_isReduced_nonReducedChainCounterexample`, `inclusionAnnGraph_nonReducedChainCounterexample_eq_top`, `pointAssociatedPrimes_nonReducedChainCounterexample_eq_empty`, `associatedPrimes_nonReducedChainCounterexample_nonempty` |
| [`Papers.arxiv_2606_15498.TwoAnnihilatorIdeals`](Papers/arxiv_2606_15498/TwoAnnihilatorIdeals.lean) | Sec. 4: Thm 4.5 & `ℚ × ℚ` counterexample | `annihilatorIdealSet_rat_prod_card`, `setAnn_zeroDivisors_rat_prod_eq_nilradical`, `infinite_zeroDivisors_rat_prod`, `not_isPrime_setAnn_zeroDivisors_rat_prod`, `inclusionAnnGraph_rat_prod_ne_top`, `isReduced_rat_prod`, `tfae_of_enatCard_annihilatorIdealSet_eq_two`, `tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two` |
| [`Papers.arxiv_2606_15498.Example47`](Papers/arxiv_2606_15498/Example47.lean) | Sec. 4: Example 4.1 on `ℤ₂[X, Y] / (X Y, X²)` | `ex47Ring`, `ex47X`, `ex47Y`, `zeroDivisors_ex47Ring_eq_span`, `nilradical_ex47Ring_eq_pair`, `enatCard_annihilatorIdealSet_ex47Ring`, `isPrime_setAnn_zeroDivisors_ex47Ring`, `inclusionAnnGraph_ex47Ring_eq_top`, `complAnnihilatorGraphEx47RingIso`, `not_isReduced_ex47Ring`, `setAnn_zeroDivisors_ex47Ring_eq_nilradical`, `infinite_zeroDivisors_ex47Ring`, `annihilatorIdealSet_ex47Ring_eq_pointAssociatedPrimes`, `not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join` |
