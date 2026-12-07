# Formalization of *A natural axiomatization of Büchi Arithmetic* (`arXiv:2605.28408v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Konstantin Kovalyov's paper *A natural axiomatization of Büchi Arithmetic* (`arXiv:2605.28408v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *A natural axiomatization of Büchi Arithmetic*
- **Author(s)**: Konstantin Kovalyov
- **Copyright**: Copyright © 2026 Konstantin Kovalyov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28408 (`arXiv:2605.28408v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For every base $k \ge 2$, base-$k$ Büchi arithmetic $\mathsf{BA}_k$ is the complete first-order theory of $(\mathbb{N}, 0, S, +, V_k, \le)$ in the ordered Büchi language $\mathcal{L}_{\mathsf{BA}} = (0, S, +, V_k, \le)$, where $V_k(x)$ is the largest power of $k$ dividing $x$ for $x > 0$ and $V_k(0) = 0$.

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–3 and Appendices A–B of `paper__1_.tex`:

1. **Axiomatizations $\mathsf{T}_k$ and $\mathsf{T}_{k,\mathrm{ind}}$**: Syntax and semantics of $\mathcal{L}_{\mathsf{BA}}$, the $\Delta_0/\Pi_1$ quantifier hierarchy, definable predicates $P_k(d)$, $x \equiv_k y$, $(x)_d = a$, $x|_d = y$, and the graph $g_m(\vec{x}) = d$, together with the comprehension-based $\Pi_1$ theory $\mathsf{T}_k$ and the $P_k$-induction variant $\mathsf{T}_{k,\mathrm{ind}}$.
2. **Arithmetical & Automaton-Run Formalization in $\mathsf{T}_k$**: Base-$k$ digit properties (`lemma_for_coefs_in_expansion`), $\Delta_0$ least-element and induction schemes on $P_k$ (`least_element_scheme`, `induction_scheme`), prefix restriction properties (`lemma_for_restriction`), $\Delta_0$-completeness for true $\Delta_0$ sentences (`prop_Delta_0_completeness`), finite-automaton run formulas $W_{A, q}(\vec{x}, d)$ and closure operations (`lemma_for_automaton_constructions`), explicit DFAs $A_0, A_S, A_+, A_{V_k}, A_\le$ (`lemma_for_basic_automata`, `corollary_base_case`), and the formalized Büchi–Bruyère theorem inside $\mathsf{T}_k$ (`theorem_Buchi_formalized`).
3. **Completeness & Induction Equivalence**: Soundness and completeness of $\mathsf{T}_k$ for $\mathsf{BA}_k$ (`main_theorem`), equivalence between $\mathsf{T}_k$ and $\mathsf{T}_{k,\mathrm{ind}}$ (`remark_on_induction`), and the semantic Büchi–Bruyère equivalence on $(\mathbb{N}, 0, S, +, V_k, \le)$ for $\mathcal{L}_{\mathsf{BA}}$ (`theorem_Buchi_Bruyere_L_BA`).

*Notes on introductory context, open questions, and minor statement adjustments*:
- Section 1 also recalls classical background results (Cobham–Semenov, Meyer, Guépin–Haase–Worrell, and Zapryagaev `arXiv:2310.16019`) as historical motivation; these are not used in Section 3 and are not re-proved here, while `theorem_Buchi_Bruyere` is bridged explicitly to $\mathcal{L}_{\mathsf{BA}}$ in `theorem_Buchi_Bruyere_L_BA`.
- Section 3 concludes with four open questions on finite axiomatizability and quantifier elimination (`paper__1_.tex`, lines 837–845), which are open problems rather than proved claims.
- Two minor guard/index adjustments in `lemma_for_basic_automata`(iv) and `corollary_base_case`(iv) are repaired in the formalized statements and accompanied by compiling counterexamples on $\mathbb{N}$ under `## Formalization Notes` below.

## Module Structure

Root umbrella module: `Papers/arxiv_2605_28408.lean` (exports `Papers.arxiv_2605_28408`).

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_28408/Language.lean` | §1–§3 | `L_BA`, `natStructure`, `IsDelta0`, `IsPi1`, `pkFormula`, `modK`, `digitEq`, `restrictEq`, `gGraph`, `T_k_base`, `T_k`, `T_k_ind`, `BA_k`, `T_k_subset_Pi1` |
| `Papers/arxiv_2605_28408/ModelTheory.lean` | §1–§3 | `nat_models_T_k`, `nat_models_T_k_ind`, `hilbertProves_of_alls`, `hilbertProves_of_forall_models` |
| `Papers/arxiv_2605_28408/BasicLemmas.lean` | §3 | `lemma_for_coefs_in_expansion`, `least_element_scheme`, `induction_scheme` |
| `Papers/arxiv_2605_28408/Restriction.lean` | §3 | `pk_trichotomy`, `lemma_for_restriction`, `exists_mGGraph_le_mSumMulK`, `mGGraph_unique` |
| `Papers/arxiv_2605_28408/DeltaZero.lean` | §3 | `numeral_add`, `realize_of_isDelta0`, `prop_Delta_0_completeness_base`, `prop_Delta_0_completeness`, `prop_Delta_0_completeness_ind` |
| `Papers/arxiv_2605_28408/Automata.lean` | §2–§3 | `FiniteAutomaton`, `isKExpansion`, `buchiLang`, `isKRecognizable`, `faProd`, `faProj`, `faProjPad`, `faPad`, `faCompl`, `faDet`, `wFormula`, `mWRun` |
| `Papers/arxiv_2605_28408/AutomataConstructions.lean` | §3, App. A | `pk_least_element_ind`, `lemma_for_automaton_constructions_ind`, `lemma_for_automaton_constructions`, `IsTrailingZeroInvariant` |
| `Papers/arxiv_2605_28408/BasicAutomata.lean` | §3, App. B | `dfaZero`, `dfaSucc`, `dfaAdd`, `dfaVp`, `dfaLe`, `lemma_for_basic_automata_ind`, `lemma_for_basic_automata` |
| `Papers/arxiv_2605_28408/BaseCase.lean` | §3 | `wGGraphFormula`, `corollary_base_case_ind`, `corollary_base_case`, `mWRun_evalTupleWord_iff`, `dfa_accepts_eq_buchiLanguage_of_wGGraphFormula`, `not_realize_erratum1Sentence_nat`, `not_realize_erratum2Sentence_nat_zero`, `not_realize_erratum2Sentence_nat_one` |
| `Papers/arxiv_2605_28408/BuchiTheorem.lean` | §3 | `dfaEmpty`, `realize_wGGraphFormula_comap_iff`, `realize_wGGraphFormula_prodInter_iff`, `realize_wGGraphFormula_compl_iff`, `realize_wGGraphFormula_projectLast_iff`, `term_dfa_exists`, `theorem_Buchi_formalized_ind`, `theorem_Buchi_formalized` |
| `Papers/arxiv_2605_28408/Completeness.lean` | §1, §3 | `theorem_Buchi_formalized_gGraph`, `theorem_Buchi_Bruyere_L_BA`, `T_k_axiomatizes_BA_k`, `T_k_isComplete`, `main_theorem`, `T_k_ind_axiomatizes_BA_k`, `T_k_equiv_T_k_ind`, `remark_on_induction` |

## Formalization Notes

During formalization of `arXiv:2605.28408v1` (`paper__1_.tex`), two minor repairable statement discrepancies in Section 3 were identified, verified against the standard model $(\mathbb{N}, 0, S, +, V_k, \le)$ under standard Lean axioms, and repaired so that all downstream results (`theorem_Buchi_formalized`, `main_theorem`, `remark_on_induction`, and `theorem_Buchi_Bruyere_L_BA`) go through without weakening:

1. **Positivity guard $0 < x|_d$ in `lemma_for_basic_automata`(iv) (`paper__1_.tex:748`, `arXiv:2605.28408v1`)**:
   - The manuscript states
     $$\forall x\, \forall y\, \forall^{P_k} d \ \Big( \big(x|_d = 0 \wedge y|_d = 0 \leftrightarrow W_{A_{V_k}, q_0}(x, y, d) \big) \wedge \big(V_k(x|_d) = y|_d \leftrightarrow W_{A_{V_k}, q_1}(x, y, d) \big) \Big).$$
   - In the DFA $A_{V_k}$ (`paper__1_.tex:601-611`), the initial state is $q_0$ and transitioning to $q_1$ requires reading $(a, 1)$ with $a > 0$. Evaluating on $(\mathbb{N}, 0, S, +, V_k, \le)$ at $(x, y, d) = (0, 0, 1)$ for any $k \ge 2$ gives $V_k(0|_1) = V_k(0) = 0 = 0|_1$, while $W_{A_{V_k}, q_1}(0, 0, 1)$ fails because the zero-length run ends at $q_0 \ne q_1$.
   - Adding the positivity guard $0 < x|_d$ yields $0 < x|_d \wedge V_k(x|_d) = y|_d \leftrightarrow W_{A_{V_k}, q_1}(x, y, d)$, proved in `Papers.arxiv_2605_28408.lemma_for_basic_automata_ind` and `Papers.arxiv_2605_28408.lemma_for_basic_automata` (`Papers/arxiv_2605_28408/BasicAutomata.lean`). The unguarded statement is encoded as `Papers.arxiv_2605_28408.erratum1Sentence` and refuted on $\mathbb{N}$ and in $\mathsf{T}_k$ by `Papers.arxiv_2605_28408.not_realize_erratum1Sentence_nat` and `Papers.arxiv_2605_28408.not_hilbertProves_erratum1Sentence` (`Papers/arxiv_2605_28408/BaseCase.lean`).

2. **Accepting state indices $\{q_0, q_1\}$ vs. $\{q_1, q_2\}$ in `corollary_base_case`(iv) (`paper__1_.tex:771`, `arXiv:2605.28408v1`)**:
   - The manuscript writes $\forall x\, \forall y\, \big(V_k(x) = y \leftrightarrow \bigvee_{i = 1, 2} W_{A_{V_k}, q_i}(x, y, g(x, y))\big)$.
   - In the definition of $A_{V_k}$ (`paper__1_.tex:601-603`), the accepting states are $q_0$ and $q_1$, while $q_2$ is the non-accepting sink state. On $(\mathbb{N}, 0, S, +, V_k, \le)$ for any $k \ge 2$, the $\{q_1, q_2\}$ disjunction fails in the forward direction at $(0, 0)$ (where $V_k(0) = 0$ and the run ends in $q_0$) and in the reverse direction at $(1, 0)$ (where $V_k(1) = 1 \ne 0$ and the run ends in the sink $q_2$).
   - Replacing $\{q_1, q_2\}$ with $\{q_0, q_1\}$ yields the intended equivalence proved in `Papers.arxiv_2605_28408.corollary_base_case_ind` and `Papers.arxiv_2605_28408.corollary_base_case` (`Papers/arxiv_2605_28408/BaseCase.lean`). The literal $\{q_1, q_2\}$ statement is encoded as `Papers.arxiv_2605_28408.erratum2Sentence` and refuted by `Papers.arxiv_2605_28408.not_realize_erratum2Sentence_nat_zero`, `Papers.arxiv_2605_28408.not_realize_erratum2Sentence_nat_one`, and `Papers.arxiv_2605_28408.not_hilbertProves_erratum2Sentence` (`Papers/arxiv_2605_28408/BaseCase.lean`).

3. **Minor typographical notes** (no effect on formalized statements):
   - `paper__1_.tex:351` (`lemma_for_coefs_in_expansion`(v), subcase (c)): writes "Case $y' > y$" and "$y - y'$" where $y > y'$ is intended.
   - `paper__1_.tex:746,900,936,943` (`lemma_for_basic_automata`(iii) and Appendix B): writes $W_{A_+, q_1}(x, y, d)$ and $W_{A+, q_1}(x, y, z, kd)$ omitting the third input variable $z$ or underscore for the 3-input automaton $A_+$.
   - `paper__1_.tex:796` (`theorem_Buchi_formalized`, negation case): writes "$\overline{A}$ is a DFA for $\psi$" where "for $\neg \psi$" is intended.
   - `paper__1_.tex:826` (`main_theorem`, proof): writes "$\mathsf{T}_k \vDash \varphi \leftrightarrow \theta$" where $\theta$ is a $\Delta_0$-sentence; formalized via syntactic provability and Gödel completeness (`hilbertProves_iff_models`).
   - `paper__1_.tex:882` (Appendix A, `lemma_for_automaton_constructions`(iii)): writes $W_{A, q}(\vec{x}, y, d)$ where the intermediate state before the final transition is $q'$ ($W_{A, q'}(\vec{x}, y, d)$).
