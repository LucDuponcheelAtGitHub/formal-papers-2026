# On A. V. Anisimov's Problem for Finding a Polynomial Algorithm Checking Inclusion of Context-Free Languages in Group Languages

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krasimir Yordzhev, *"On A. V. Anisimov's problem for finding a polynomial algorithm checking inclusion of context-free languages in group languages"*, `arXiv:2602.18305v1` (*Filomat* 38(12), 2024, pp. 4157–4166).

> **Refutation Notice (`arXiv:2602.18305v1`)**: All definitions and results of Sections 1–3 (Theorem 2.1, Theorem 3.3, Example 3.4 with Figure 2, and Theorem 3.5), the walk characterization in Theorem 4.1, the finiteness of Kleene walk sets in Proposition 4.2, Equations (9) and (10), and the one-sided soundness implications `(iv) → (iii) → (i)` and `(i) ↔ (ii)` in Theorem 4.3, together with the soundness and operation-count bounds of Algorithm 4.4 and Theorem 4.5, hold unconditionally and are proved in Lean 4. However, the converse implications `(i) → (iii)` and `(i) → (iv)` asserted in **Equation (8)** (`Yordzhev.tex:409`), in **Theorem 4.3** (`Yordzhev.tex:469`), and in **Theorem 4.5** (`Yordzhev.tex:550`) do not hold in full generality on reduced strict Chomsky normal form grammars. Public disproofs under standard Lean axioms (`Papers.arxiv_2602_18305.disproof_equation_8`, `Papers.arxiv_2602_18305.disproof_theorem_4_3`, and `Papers.arxiv_2602_18305.disproof_theorem_4_5`), the general structural obstruction (`Papers.arxiv_2602_18305.no_binary_rule_of_algorithm44Accepts`), a standing-hypothesis non-vacuity witness (`Papers.arxiv_2602_18305.standing_hypotheses_nonvacuous`), and the sharp repaired equivalences when $P_{1Z}$ has trivial Dyck projections are formalized in `Papers/arxiv_2602_18305/Refutation.lean`. Dependent **Corollary 4.6** (`Yordzhev.tex:559`) is omitted (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *On A. V. Anisimov's problem for finding a polynomial algorithm checking inclusion of context-free languages in group languages*
- **Author(s)**: Krasimir Yordzhev
- **Copyright**: Copyright © 2026 Krasimir Yordzhev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18305 (`arXiv:2602.18305v1`); DOI: https://doi.org/10.2298/FIL2412157Y; Filomat, 2024, Volume 38, Issue 12, Pages: 4157-4166
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All citations below refer to the compiled source `Yordzhev.tex` (`arXiv:2602.18305v1`).

### Background on Incomplete Walks in Section 4

In Section 3 (Definition 3.2, `Yordzhev.tex:211`), each binary production $A \to BC \in \Pi$ generates two arcs in $H_\Gamma$: $\overrightarrow{AB}$ labeled $\langle \varepsilon, C \rangle$ and $\overrightarrow{ZC}$ labeled $\langle \varepsilon, C' \rangle$, where $C, C'$ lie in the restricted Dyck monoid $T$ with $C C' = e$. By Theorem 3.3 (`Yordzhev.tex:240`), a walk $\pi$ in $H_\Gamma$ from $A_i$ to $Z$ corresponds to a valid derivation in $\Gamma$ if and only if its label $l(\pi) = \langle \alpha, \omega \rangle$ has trivial Dyck component $\omega = e$.

In Section 4 (`Yordzhev.tex`, Section 4), the walk sets $P_{iZ}$, $\widehat{P_{1Z}}$, and $\mathcal{K}_{ij}^{n+1}$ are defined as sets of **all** directed walks in $H_\Gamma$ between the specified endpoints, without restricting to walks whose $T$-component equals $e$. This affects four statements in Section 4 as detailed below.

### Equation (8) (`Yordzhev.tex:409`)

In Equation (8) (`Yordzhev.tex:409`), the forward implication $L(\Gamma, A_i) \subseteq \mathfrak{L}(G) \Rightarrow l_G(P_{iZ}) = \{1_{\mathcal{U}_G}\}$ does not hold in general, because $P_{iZ}$ contains incomplete walks (such as $A_1 \to B \to Z$ taking only the opening arc of $A_1 \to BC$) whose $T$-component $\omega \neq e$ is nontrivial and whose terminal word $\alpha$ need not lie in $L(\Gamma, A_1)$ or $\mathfrak{L}(G)$.

- Refuted by `Papers.arxiv_2602_18305.disproof_equation_8` on `counterexampleGrammar` over $F_4$.
- The reverse implication (`←`) is proved unconditionally in `Papers.arxiv_2602_18305.walkSetLabels_walksToSink_subset_one_imp_languageAt_subset_groupLanguage`.
- The sharp bidirectional equivalence when every walk in $P_{iZ}$ has trivial Dyck projection is proved in `Papers.arxiv_2602_18305.walkSetLabels_walksToSink_eq_one_iff_languageAt_subset_groupLanguage_of_dyck_trivial`.

### Theorem 4.3 (`Yordzhev.tex:469`)

In Theorem 4.3 (`Yordzhev.tex:469`), the implications `(iv) → (iii) → (i)` and `(i) ↔ (ii)` hold unconditionally (the proof of `(iii) → (i)` in `Yordzhev.tex:494–500` is valid), whereas the forward implications `(i) → (iv)` and `(i) → (iii)` (attributed in `Yordzhev.tex:486` to Equations (8) and (9)) fail whenever $\widehat{P_{1Z}}$ or $\mathcal{K}_{1,n+1}^{n+1}$ contains a walk with nontrivial Dyck projection.

- Both converse implications `(i) → (iii)` and `(i) → (iv)` are individually refuted by `Papers.arxiv_2602_18305.disproof_theorem_4_3`.
- The unconditional soundness chain `(iv) → (iii) → (i)` and `(i) ↔ (ii)` are proved in `Papers.arxiv_2602_18305.theorem43_sound_chain` and `Papers.arxiv_2602_18305.theorem43_i_iff_ii`.
- The sharp repaired 4-way equivalence when every walk $\pi \in P_{1Z}$ has trivial Dyck projection `evalWord (walkDyckWord π) = 1` is proved in `Papers.arxiv_2602_18305.theorem43_repaired_tfae_of_dyck_trivial`.

### Algorithm 4.4 (`Yordzhev.tex:511`) and Theorem 4.5 (`Yordzhev.tex:550`)

Algorithm 4.4 (`Yordzhev.tex:511`) and Theorem 4.5 (`Yordzhev.tex:550`) are sound as a one-sided sufficient test: if Algorithm 4.4 outputs `True`, then $L(\Gamma, A_1) \subseteq \mathfrak{L}(G)$, and the matrix loop executes at most $(n+1)^3$ union/multiplication steps and $n+1 \le (n+1)^2$ star-multiplication steps (`Papers.arxiv_2602_18305.algorithm44_sound`, `Papers.arxiv_2602_18305.alg44Decide_sound`, and `Papers.arxiv_2602_18305.theorem45_soundness_and_ops`). However, Algorithm 4.4 outputs `False` even when $L(\Gamma, A_1) \subseteq \mathfrak{L}(G)$ holds.

- More generally, `Papers.arxiv_2602_18305.no_binary_rule_of_algorithm44Accepts` proves that on **every** reduced weak-CNF grammar with at least one binary production $A \to BC$, there exists a walk $\pi \in P_{1Z}$ whose Dyck component is of the form $P \cdot C \neq e$, so `algorithm44Accepts` (and $W_3 = \{1\}$, $W_2 = \{1\}$) can hold only when $\Gamma$ has no binary rules (hence a single nonterminal).
- Decision completeness in Theorem 4.5 is refuted by `Papers.arxiv_2602_18305.disproof_theorem_4_5` (and `Papers.arxiv_2602_18305.counterexampleGrammar_alg44Decide_false` for the computable finite-set implementation `alg44Decide`).
- The sharp bidirectional equivalence under trivial Dyck projections is proved in `Papers.arxiv_2602_18305.languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial`.

### Corollary 4.6 (`Yordzhev.tex:559`) and Remark 4.7 (`Yordzhev.tex:565`)

Downstream **Corollary 4.6** (`Yordzhev.tex:559`, polynomial-time decision consequence for Algorithm 4.4) depends on the refuted decision equivalence in Theorem 4.5 (because Algorithm 4.4 does not decide $L(\Gamma) \subseteq \mathfrak{L}(G)$ in general, and there is no formal bit-complexity model); it is therefore intentionally omitted. The underlying $(n+1)^3$ and $(n+1)^2$ semiring operation-count bounds are formalized in `Papers.arxiv_2602_18305.theorem45_soundness_and_ops`. **Remark 4.7** (`Yordzhev.tex:565`) is an informal bitwise-representation implementation note without a formal bit-complexity model.

### Constructive Counterexample and Witnesses (`Papers/arxiv_2602_18305/Refutation.lean`)

- `Papers.arxiv_2602_18305.CounterexampleGroup` and `Papers.arxiv_2602_18305.counterexampleVal`: the free group $F_4 = \langle x_0, x_1, x_2, x_3, x_0', x_1', x_2', x_3' \mid x_i x_i' = \varepsilon \rangle$ (`PresentedGroup (PresentedGroup.symmRels (Fin 4))`) with symmetric generator valuation `PresentedGroup.of` (satisfying Equations (1) and (2)) and constructive word-problem decidability `Papers.arxiv_2602_18305.counterexampleGroup_decidableWordProblem`.
- `Papers.arxiv_2602_18305.counterexampleGrammar`: the reduced (`counterexampleGrammar_isReduced`), strict Chomsky normal form (`counterexampleGrammar_isCNF`), non-empty (`counterexampleGrammar_nonempty`) context-free grammar with nonterminals $\{S, A, B, C\}$ and productions $S \to AB$, $S \to SC$, $C \to AB$, $A \to x_0$, $B \to x_0'$, generating $L(\Gamma, S) = \{(x_0 x_0')^k \mid k \ge 1\} \subseteq \mathfrak{L}(F_4)$ (`counterexampleGrammar_language_subset_groupLanguage`).
- The simple walk $\pi_0 = (S \to A)(A \to Z) \in \widehat{P_{1Z}}$ has label $\langle x_0, B \rangle \neq 1_{\mathcal{U}_G}$, giving `counterexampleGrammar_exists_witness_mem_witnessW2`, `counterexampleGrammar_walkSetLabels_walksToSink_ne_one`, `counterexampleGrammar_witnessW2_ne_one`, and `counterexampleGrammar_algorithm44_rejects`.
- `Papers.arxiv_2602_18305.disproof_equation_8`, `Papers.arxiv_2602_18305.disproof_theorem_4_3`, `Papers.arxiv_2602_18305.disproof_theorem_4_5`, and `Papers.arxiv_2602_18305.standing_hypotheses_nonvacuous`: public disproofs with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) quantifying over all standing and local hypotheses of `arXiv:2602.18305v1`, plus an unconditional standing-hypothesis non-vacuity witness.

## Overview & Mathematical Scope

This formalization is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Background theory (`PaperLib/Computability/ContextFree/`)**: nonterminal state languages, reducedness, and weak/strict Chomsky normal form predicates (`Basic.lean`, `NormalForm.lean`), the restricted Dyck monoid $T$ with van der Waerden stack reduction and decidable word problem (`Dyck.lean`), group languages $\mathfrak{L}(G)$ and Anisimov's bounded test-set characterization (`GroupLanguage.lean`), closure properties (`Closure.lean`), and labeled transition diagrams with path-cycle decomposition and Kleene walk hierarchies $\mathcal{K}_{ij}^k$ (`TransitionDiagram.lean`).
- **Core definitions (`Papers/arxiv_2602_18305/Defs.lean`)**: Section 1–2 recalls (`groupLanguage`, `restrictedDyckLanguage`, `anisimov_subset_groupLanguage_iff`), the product monoid $\mathcal{U} = \Sigma^* \times T$ (Definition 3.1), and the finite transition diagram $H_\Gamma$ with terminal and Dyck walk projections (Definition 3.2).
- **Graph representation of context-free languages (`Papers/arxiv_2602_18305/GraphRepresentation.lean`)**: exact walk characterization $\alpha \in L(\Gamma, A) \iff \exists \pi : A \leadsto Z,\ l(\pi) = \langle \alpha, e \rangle$ (Theorem 3.3), the 5-nonterminal, 16-arc balanced-word grammar of Example 3.4 and Figure 2, and non-vacuity witness `theorem33_nonvacuous`.
- **Chomsky–Schützenberger theorem (`Papers/arxiv_2602_18305/ChomskySchutzenberger.lean`)**: constructive proof of Theorem 3.5 ($L \text{ is context-free} \iff L = h(\mathfrak{D}_{2n} \cap L_1)$) derived from Theorem 3.3 via `NFA.toDFA`, together with `chomskySchutzenberger_nonvacuous`.
- **Inclusion in group languages and Algorithm 4.4 (`Papers/arxiv_2602_18305/GroupInclusion.lean`)**: Section 4, including the group-evaluated label monoid $\mathcal{U}_G = G \times T$, anti-involution $u' = \langle \alpha', \omega' \rangle$, Theorem 4.1 characterizing $L(\Gamma, A_i) \cap \mathfrak{L}(G)$, Proposition 4.2 on the finiteness of $\mathcal{K}_{ij}^k$, Equations (9)–(11), inductive matrix equations $g_{ij}^{k+1} = g_{ij}^k \cup g_{ik}^k g_{kj}^k$, unconditional soundness `(iv) → (iii) → (i)` and `(i) ↔ (ii)` of Theorem 4.3, Algorithm 4.4, Theorem 4.5 operation-count bounds, and `section4_soundness_nonvacuous`.
- **Sharp repaired equivalences and formal refutations (`Papers/arxiv_2602_18305/Refutation.lean`)**: sharp repaired equivalences under trivial Dyck projections (`theorem43_repaired_tfae_of_dyck_trivial`, `languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial`), general binary-rule obstruction (`no_binary_rule_of_algorithm44Accepts`), constructive $F_4$ counterexample, formal disproofs (`disproof_equation_8`, `disproof_theorem_4_3`, `disproof_theorem_4_5`), and `standing_hypotheses_nonvacuous`.

## Module Map

- `Papers/arxiv_2602_18305.lean`: root module re-exporting all five paper modules.
- `Papers/arxiv_2602_18305/Defs.lean`: Section 1–2 recalls (`groupLanguage`, `monoidalLanguage`, `restrictedDyckLanguage`, `anisimov_subset_groupLanguage_iff`), Definition 3.1 ($\mathcal{U}$), and Definition 3.2 ($H_\Gamma$).
- `Papers/arxiv_2602_18305/GraphRepresentation.lean`: Section 3 Theorem 3.3 and Example 3.4 (Figure 2).
- `Papers/arxiv_2602_18305/ChomskySchutzenberger.lean`: Section 3 Theorem 3.5 (Chomsky–Schützenberger theorem).
- `Papers/arxiv_2602_18305/GroupInclusion.lean`: Section 4 ($\mathcal{U}_G$, $u'$, Theorem 4.1, Proposition 4.2, Equations (8)–(11) sufficiency, sound directions of Theorem 4.3, Algorithm 4.4 including computable finite-set `alg44Decide`, and Theorem 4.5 operation-count bounds).
- `Papers/arxiv_2602_18305/Refutation.lean`: sharp repaired equivalences, `no_binary_rule_of_algorithm44Accepts`, $F_4$ counterexample, formal disproofs (`disproof_equation_8`, `disproof_theorem_4_3`, `disproof_theorem_4_5`), `counterexampleGrammar_alg44Decide_false`, and `standing_hypotheses_nonvacuous`.

## Theorem Correspondence

| Source (`Yordzhev.tex`, `arXiv:2602.18305v1`) | Lean 4 Declaration | Notes |
| :--- | :--- | :--- |
| Definition 1.1 ($\mathfrak{L}(G)$, `Yordzhev.tex:62`) | `Papers.arxiv_2602_18305.groupLanguage` | Recall of `Language.groupLanguage` in `PaperLib.Computability.ContextFree.GroupLanguage` |
| Equation (3) ($\mathfrak{L}(M)$, `Yordzhev.tex:105`) | `Papers.arxiv_2602_18305.monoidalLanguage` | Monoidal language $\mathfrak{L}(M) \subseteq \Sigma^*$ generalizing `groupLanguage` |
| Equation (4) ($\mathfrak{D}_{2n}$, `Yordzhev.tex:111`) | `Papers.arxiv_2602_18305.restrictedDyckLanguage` | Recall of `RestrictedDyckMonoid.dyckLanguage` in `PaperLib.Computability.ContextFree.Dyck` |
| Theorem 2.1 (`Yordzhev.tex:136`) | `Papers.arxiv_2602_18305.anisimov_subset_groupLanguage_iff` | Recall of `ContextFreeGrammar.subset_groupLanguage_iff_anisimovW1` |
| Definition 3.1 ($\mathcal{U} = \Sigma^* \times T$, `Yordzhev.tex:176`) | `Papers.arxiv_2602_18305.UMonoid`, `mkU` | Built on `FreeMonoid T` and `RestrictedDyckMonoid 𝒩` |
| Definition 3.2 ($H_\Gamma$, `Yordzhev.tex:211`) | `Papers.arxiv_2602_18305.GraphVertex`, `DiagramArc`, `diagramLabel` | Multiset of arcs indexed by grammar productions |
| Theorem 3.3 (`Yordzhev.tex:240`) | `Papers.arxiv_2602_18305.mem_languageAt_iff_exists_walk` | Necessity and sufficiency (`derives_imp_exists_walk`, `exists_walk_imp_derives`) |
| Example 3.4 and Figure 2 (`Yordzhev.tex:291–302`) | `Papers.arxiv_2602_18305.example34Grammar`, `example34Diagram_parallel_arcs`, `example34Grammar_language_eq` | Verifies CNF, reducedness, parallel arcs in $H_\Gamma$, and exact language $\{w \in \{a,b\}^+ \mid \#_a(w) = \#_b(w)\}$ |
| Theorem 3.5 (`Yordzhev.tex:307`) | `Papers.arxiv_2602_18305.chomskySchutzenberger` | Constructively derived from Theorem 3.3 via `NFA.toDFA` |
| Theorem 4.1 (`Yordzhev.tex:374`) | `Papers.arxiv_2602_18305.mem_languageAt_and_mem_groupLanguage_iff` | Walk characterization of $L(\Gamma, A_i) \cap \mathfrak{L}(G)$ |
| Equation (8) (`Yordzhev.tex:409`) | `walkSetLabels_walksToSink_subset_one_imp_languageAt_subset_groupLanguage`, `walkSetLabels_walksToSink_eq_one_iff_languageAt_subset_groupLanguage_of_dyck_trivial`, `disproof_equation_8` | Sufficient direction (`←`), sharp Dyck-trivial iff repair, and formal disproof of forward direction (`→`) under all standing hypotheses (see `## Formalization Notes`) |
| Proposition 4.2 (`Yordzhev.tex:440`) | `Papers.arxiv_2602_18305.finite_kleeneDiagramWalks` | Finiteness of $\mathcal{K}_{ij}^k$ for all $i, j, k$ |
| Equations (9) and (10) (`Yordzhev.tex:456–460`) | `omega3_subset_omega5`, `omega5_subset_walkSetLabels_walksToSink`, `omega4_subset_omega6`, `witnessW2_subset_witnessW3` | Inclusions between $(\Omega_3, \Omega_4, W_2)$ and $(\Omega_5, \Omega_6, W_3)$ |
| Theorem 4.3 (`Yordzhev.tex:469`) | `theorem43_sound_chain`, `theorem43_i_iff_ii`, `theorem43_repaired_tfae_of_dyck_trivial`, `disproof_theorem_4_3` | Unconditional `(iv) → (iii) → (i)` and `(i) ↔ (ii)`, sharp Dyck-trivial TFAE repair, and formal disproof of `(i) → (iii)` and `(i) → (iv)` |
| Algorithm 4.4 (`Yordzhev.tex:511`) | `algorithm44Accepts`, `alg44Decide`, `alg44Decide_eq_true_iff`, `algorithm44_sound`, `languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial`, `no_binary_rule_of_algorithm44Accepts`, `counterexampleGrammar_alg44Decide_false` | Set-theoretic semantics, computable finite-set decision procedure (`alg44Decide`), unconditional one-sided soundness, binary-rule obstruction, and sharp Dyck-trivial equivalence |
| Theorem 4.5 (`Yordzhev.tex:550`) | `theorem45_soundness_and_ops`, `disproof_theorem_4_5` | Soundness + $(n+1)^3$ and $(n+1)^2$ operation bounds proved; decision completeness disproved |
| Corollary 4.6 (`Yordzhev.tex:559`) | *Omitted (depends on refuted Theorem 4.5)* | Polynomial-time decision consequence fails because Algorithm 4.4 is incomplete |
