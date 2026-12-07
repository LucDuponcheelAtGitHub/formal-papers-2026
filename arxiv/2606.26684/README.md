# Parallel Communicating Finite Automata: The Non-Forgetting Model (`arXiv:2606.26684`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jana Schulz, *"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`, DOI `10.4204/EPTCS.446.6`). Every definition, example, lemma, proposition, theorem, corollary, and hierarchy separation in the paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the sharp degree bound `k ≥ 3` (and compiling `k = 1, 2` counterexamples) documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Parallel Communicating Finite Automata: The Non-Forgetting Model*
- **Author(s)**: Jana Schulz
- **Copyright**: Copyright © 2026 Jana Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26684 (`arXiv:2606.26684v1`); DOI: https://doi.org/10.4204/EPTCS.446.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- **Mathlib**: `Language`, `Language.IsRegular`, `DFA`, `NFA`, `Relation.ReflTransGen`, finite combinatorics (`Fintype`, `Finset.sort`, Pigeonhole).
- **Cslib**: `Cslib.Automata.Acceptor` instance for `MultiHeadFA`.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2606_26684` and are exported via `Papers/arxiv-2606.26684.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `NfPCFA`, classical `PCFA`, `MultiHeadFA`, configurations, returning/non-returning steps, language families, degree monotonicity |
| `BasicProperties.lean` | Lemma 1 (`toSingleValuedKappa`), Example 1 (`exBasicsAutomaton`), degree-1 regular-language equivalence |
| `Inclusions.lean` | Theorem 1 (`PCFA ⊆ nfPCFA` for centralized modes), Theorem 2 (`nfPCFA(k) ⊆ k-FA`), degree-1 equalities |
| `MultiHeadReturning.lean` | Theorem 3 (`k-DFA ⊆ nfDRCPCFA(k)`), Corollary 1, Theorem 4 (`nfRCPCFA(k) = k-NFA`) |
| `MultiHeadSimulations.lean` | Theorem 5 (`k-NFA ⊆ nfCPCFA(k)`), Corollary 2, Theorem 6 (`k-DFA ⊆ nfDPCFA(k)`, family equalities) |
| `WitnessLanguages.lean` | Alphabet `Sym5`, witness languages `langLrc` (`L_rc`) and `langLrcc` (`L_rcc`), unique decomposition, `2-DFA` for `L_rc` |
| `WitnessLrcDefs.lean`, `WitnessLrc.lean` | Proposition 1: explicit `DCPCFA(3)` recognizing `L_rc` (`L_rc ∈ ℒ(DCPCFA(k))` for all `k ≥ 3`) |
| `WitnessLrccDefs.lean`, `WitnessLrcc.lean` | Theorem 7 positive half (sharp `k ≥ 3`): explicit `DRPCFA(3)` recognizing `L_rcc` |
| `LowerBoundsCore.lean` | Counting/Pigeonhole primitives, `MultiHeadRun`, `NfDcpcfaRun`, segment transfer, stuckness, unary-block rational-speed periodicity |
| `LowerBoundsTwoHead.lean` | `L_rcc ∉ ℒ(2-DFA)` (and `1-DFA`, `DRPCFA(1/2)`, `nfDRPCFA(1/2)`), plus `L_rc ∉ ℒ(nfDCPCFA(2))` |
| `LowerBounds.lean` | Theorem 7 negative half (`L_rcc ∉ ℒ(nfDCPCFA(k))` for all `k ≥ 1`) and strict inclusions for all `k ≥ 2` |

## Main Results

Every declaration below lives in `namespace Papers.arxiv_2606_26684`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`DefnfPCFA`, `:185-204`) | `TapeSymbol`, `Move`, `CompState`, `NfPCFA` | Formalized |
| Definition 2 (`DefConfig`, `:214-216`) | `NfPCFAConfig`, `NfPCFA.initConfig` | Formalized |
| Definition 3 (`DefSuccConfigRel`, `:223-248`) | `NfPCFA.Step false` | Formalized |
| Definition 4 (`:254-261`) | `NfPCFA.IsAcceptingConfig`, `NfPCFA.Accepts`, `NfPCFA.language` | Formalized |
| Lemma 1 (`:265-290`) | `NfPCFA.toSingleValuedKappa`, `NfPCFA.exists_equiv_singleValuedKappa` | Proved |
| Remark 1 (`:292-304`) | `NfPCFA.IsSingleValuedKappa`, `NfPCFA.IsDeterministic`, `NfPCFA.IsCentralized` | Formalized |
| Definition 5 (`DefnfRPCFA`, `:306-309`) | `NfPCFA.Step true`, `NfPCFAConfig.IsQueried` | Formalized |
| Example 1 (`ExBasics`, `:311-356`) | `exBasicsAutomaton`, `exBasics_nonReturning_trace`, `exBasics_returning_trace`, `exBasics_language_eq_zero` | Proved |
| Degree-1 regular collapse (`:208-209`) | `oneNFALang_eq_regular`, `oneDFALang_eq_regular`, `nfDCPCFA_one_eq_oneDFA`, `nfPCFA_one_eq_regular` | Proved |
| Theorem 1 (`Th-PCFAinnfPCFA`, `:363-371`) | `pcfaFamily_centralized_subset_nfPCFAFamily`, `cpcfaLang_subset_nfCPCFALang`, `rcpcfaLang_subset_nfRCPCFALang`, `dcpcfaLang_subset_nfDCPCFALang`, `drcpcfaLang_subset_nfDRCPCFALang` | Proved |
| Theorem 2 (`Th-nfPCFAkinkFA`, `:384-393`) | `nfPCFAFamily_subset_kNFALang`, `nfPCFAFamily_det_subset_kDFALang` | Proved |
| Theorem 3 (`Th-kDFA-in-nfDRCPCFAk`, `:395-448`) | `kDFALang_subset_nfDRCPCFALang` | Proved |
| Corollary 1 (`Cor-nfDRCPCFAk=kDFA`, `:450-454`) | `nfDRCPCFALang_eq_kDFALang` | Proved |
| Theorem 4 (`Th-kNFA-in-nfRCPCFAk`, `:458-460`) | `nfRCPCFALang_eq_kNFALang` | Proved |
| Theorem 5 (`Th-kFA-in-nfCPCFAk`, `:462-510`) | `kNFALang_subset_nfCPCFALang` | Proved |
| Corollary 2 (`Cor-nfCPCFAk=kNFA`, `:512-517`) | `nfCPCFALang_eq_kNFALang` | Proved |
| Theorem 6 (`:519-525`) | `kDFALang_subset_nfDPCFALang`, `nfPCFA_family_equalities` | Proved |
| Proposition 1 (`:536-542`) | `langLrc`, `dcpcfaLrc`, `lrc_mem_dcpcfa`, `lrc_mem_nfDCPCFA` (`k ≥ 3`) | Proved |
| Theorem 7 negative part (`:547-655`) | `langLrcc`, `lrcc_not_mem_nfDCPCFA`, `lrcc_not_mem_dcpcfa` (`k ≥ 1`) | Proved |
| Theorem 7 positive part (`:547-554`) | `drpcfaLrcc`, `lrcc_mem_drpcfa`, `lrcc_mem_kDFA`, `lrcc_mem_nfDRPCFA` (`k ≥ 3`; see note below) | Proved (sharp `k ≥ 3`) |
| Theorem 7 `k = 1, 2` counterexamples (`:547-552`) | `lrcc_not_mem_oneDFA`, `lrcc_not_mem_twoDFA`, `lrcc_not_mem_drpcfa_one`, `lrcc_not_mem_drpcfa_two`, `lrcc_not_mem_nfDRPCFA_one`, `lrcc_not_mem_nfDRPCFA_two` | Proved |
| Strict inclusions & Figure 1 (`:544, 658-679`) | `lrc_mem_twoDFA`, `lrc_not_mem_nfDCPCFA_two`, `nfDCPCFALang_ssubset_kDFALang`, `dcpcfaLang_ssubset_kDFALang`, `nfDCPCFALang_ssubset_nfDRCPCFALang`, `nfDCPCFALang_ssubset_nfDPCFALang`, `nfDCPCFALang_ssubset_nfDRPCFALang` (`k ≥ 2`) | Proved |

## Formalization Notes

- **Sharp degree threshold for Theorem 7 (`main.tex:547-552`, `arXiv:2606.26684`)**:
  The statement of Theorem 7 in `main.tex:548` asserts for all $k \ge 1$ that $L_{rcc} \in \mathcal{L}(\mathrm{DRPCFA}(k))$ (and hence $\mathcal{L}(k\text{-}\mathrm{DFA})$ and $\mathcal{L}(\mathrm{nfDRPCFA}(k))$) while $L_{rcc} \notin \mathcal{L}(\mathrm{nfDCPCFA}(k))$ (and hence $\notin \mathcal{L}(\mathrm{DCPCFA}(k))$), and its proof (`main.tex:552`) appeals to Bordihn et al. (2012) to restrict to $k \ge 3$.
  - **Non-membership holds for all $k \ge 1$**: formalized unconditionally as `Papers.arxiv_2606_26684.lrcc_not_mem_nfDCPCFA` and `Papers.arxiv_2606_26684.lrcc_not_mem_dcpcfa`.
  - **Membership fails for $k = 1$ and $k = 2$**: because checking both $u = u'$ across the outer blocks and $v = v'$ across the nested inner blocks requires at least three heads, $L_{rcc} \notin \mathcal{L}(2\text{-}\mathrm{DFA})$ (and therefore $L_{rcc}$ lies outside $\mathcal{L}(1\text{-}\mathrm{DFA})$, $\mathcal{L}(\mathrm{DRPCFA}(k))$, and $\mathcal{L}(\mathrm{nfDRPCFA}(k))$ for $k \in \{1, 2\}$). These counterexamples are proved unconditionally under standard Lean axioms in `LowerBoundsTwoHead.lean` as `Papers.arxiv_2606_26684.lrcc_not_mem_twoDFA`, `Papers.arxiv_2606_26684.lrcc_not_mem_oneDFA`, `Papers.arxiv_2606_26684.lrcc_not_mem_drpcfa_one`, `Papers.arxiv_2606_26684.lrcc_not_mem_drpcfa_two`, `Papers.arxiv_2606_26684.lrcc_not_mem_nfDRPCFA_one`, and `Papers.arxiv_2606_26684.lrcc_not_mem_nfDRPCFA_two`.
  - **Sharp repair and full strict hierarchy**: the positive membership direction holds for all $k \ge 3$ (`Papers.arxiv_2606_26684.lrcc_mem_drpcfa`, `Papers.arxiv_2606_26684.lrcc_mem_kDFA`, `Papers.arxiv_2606_26684.lrcc_mem_nfDRPCFA`). For $k = 2$, the strict inclusion $\mathcal{L}(\mathrm{nfDCPCFA}(2)) \subset \mathcal{L}(2\text{-}\mathrm{DFA})$ still holds via $L_{rc}$ (`Papers.arxiv_2606_26684.lrc_mem_twoDFA` and `Papers.arxiv_2606_26684.lrc_not_mem_nfDCPCFA_two`), giving the full strict hierarchy `Papers.arxiv_2606_26684.nfDCPCFALang_ssubset_kDFALang` and `Papers.arxiv_2606_26684.dcpcfaLang_ssubset_kDFALang` for all $k \ge 2$ (while at $k = 1$, all deterministic and nondeterministic variants collapse to regular languages: `Papers.arxiv_2606_26684.nfDCPCFA_one_eq_oneDFA`, `Papers.arxiv_2606_26684.nfPCFA_one_eq_regular`).
