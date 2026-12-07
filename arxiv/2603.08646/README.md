# On the Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic (`arXiv:2603.08646v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following formalization notes record mathematical discrepancies observed in the compiled v2 source `Kontinen_Ciardelli_revised.tex` (`arXiv:2603.08646v2`, EPTCS 447, 2026) together with compiling counterexamples and amended bounds in Lean 4.

### 1. Finite domain size $k = q^2$ in the proof of Theorem 4.2 (§4, lines 491–493)

- **Source location**: `Kontinen_Ciardelli_revised.tex`, Section 4, proof of Theorem 4.2 (lines 491–493).
- **Source statement**: For a two-sorted sentence $\phi^*$ of quantifier rank $q$, the proof sets $k = q^2$ and $K = \{1, \dots, k\}$, claiming that within $q$ moves Spoiler picks up to $q$ elements of $\mathbb{N}^2 \cup \mathbb{N}$ corresponding to at most $q^2 = k$ natural numbers, so that $M_K^*$ and $M_{\mathbb{N}}^*$ agree on all two-sorted formulas of quantifier rank up to $q$.
- **Note**:
  1. For $q = 1$, $k = q^2 = 1$ gives a valid nonempty full model $M_{K_1} = (K_1^2, K_1, I_{K_1})$ with $|K_1| = 1$. However, a single world move $w = (0, 1) \in \mathbb{N}^2$ involves **$2 = 2q > q^2 = 1$** distinct natural numbers. Consequently, the quantifier-rank-$1$ two-sorted sentence $\sigma_{=} := \forall w^{\text{world}}\, (a^*(w) = b^*(w))$ holds in $M_{K_1}^*$ (since $|K_1| = 1$ forces $a_w = b_w$) and fails in $M_{\mathbb{N}}^*$ (at $w = (0, 1)$, where $0 \neq 1$).
  2. For $q = 0$, $k = q^2 = 0$ yields $K = \emptyset$, violating the standing non-emptiness condition on domains and world sets (lines 173, 419). (Similarly, in the proof of Theorem 3.6 at line 344, $k = 0$ produces $K = \emptyset$ unless $k \ge 1$ is taken, e.g. $\max(1, k)$.)
- **Lean counterexample**: `Papers.arxiv_2603_08646.erratum_q_one_k_one_counterexample` in `Papers/arxiv_2603_08646/InqBQTheorem4.lean` proves:
  - `msQuantifierRank sigmaEqAB = 1` (`msQuantifierRank_sigmaEqAB`),
  - `(modelK (1 ^ 2)).carrier ⊨ sigmaEqAB` (`realize_modelK_one_sigmaEqAB`), and
  - `¬ (modelNat.carrier ⊨ sigmaEqAB)` (`not_realize_modelNat_sigmaEqAB`).
- **Formalization**: Taking $k \ge \max(1, 2q)$ (for instance, $k = 2q + 1$) ensures both nonemptiness of $W$ and $D$ for all $q \ge 0$ and enough distinct elements ($2$ new coordinates per world quantifier, $1$ per individual quantifier) to sustain Duplicator's $q$-step back-and-forth strategy. This repaired equivalence is proved in `Papers.arxiv_2603_08646.modelK_elemEquiv_upTo_rank` and `Papers.arxiv_2603_08646.modelK_max_elemEquiv_upTo_rank`, which yield Theorem 4.2 (`theorem4_inqbq_not_twoSortedFO`) unchanged.

## Source & Attribution

- **Title**: *On the Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic*
- **Author(s)**: Juha Kontinen, Ivano Ciardelli
- **Copyright**: Copyright © 2026 Juha Kontinen, Ivano Ciardelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08646v2 (`arXiv:2603.08646v2`); DOI: https://doi.org/10.4204/EPTCS.447.31; EPTCS 447, 2026, pp. 552-566
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the results in Juha Kontinen and Ivano Ciardelli, *"On the Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic"*, EPTCS 447, 2026, pp. 552–566 (`arXiv:2603.08646v2`, compiled from `Kontinen_Ciardelli_revised.tex`). No custom axioms or imported megatheorems are used.

The formalization establishes that:
1. Adding the range-generating universal quantifier `[x]` to inquisitive team logic (`InqBT + [x]`) yields a sentence defining model finiteness (`finitenessSentence`, Theorem 3.1), whence `InqBT + [x]` exceeds first-order logic (Corollary 3.2), violates both satisfiability and entailment compactness (Definition 3.3, Theorem 3.4), characterizes standard arithmetic `(ℕ, 0, 1, +, *, ≤)` up to isomorphism, and has a non-arithmetical set of validities (Theorem 3.5).
2. Stripping `[x][y]` from that sentence leaves an open `InqBT` formula `openPhi` that is not equivalent to any first-order sentence over the binary-relation team expansion (Theorem 3.6), and `InqBT` model checking over finite `{V, C}`-structures is `coNP`-complete (Theorem 3.7).
3. Translating `openPhi` via two constants `a, b` into inquisitive first-order logic (`InqBQ`) yields a sentence `phiAB` defining finiteness on full information models (Proposition 4.1) and having no equivalent sentence in the two-sorted first-order translation over `(world, elem)` (Theorem 4.2). (The proof of Theorem 4.2 is formalized using the repaired Ehrenfeucht–Fraïssé domain bound `k ≥ max 1 (2 * q)`, alongside a compiling counterexample to the paper's `k = q^2` choice; see `## Formalization Notes`.)

## Section-to-Module Map

| Source section | Lean module(s) | Main formalizations |
|:--- |:--- |:--- |
| §2 Preliminaries: Definitions 2.1, 2.5; Propositions 2.2–2.4, 2.6 (lines 150–252) | `Papers/arxiv_2603_08646/Semantics.lean` | Syntax (`Atom`, `ClassicalFormula`, `InqBTFormula`, `InqBTeFormula`), `Supports`, `SupportsBT`, `Satisfies`, `IsFlat`, Propositions 2.2–2.4 and 2.6 (`Supports.anti`, `supports_empty`, `supports_congr_restrictTeam`, `supports_classical_iff`, `satisfies_classicalSentence_iff`), `{∨i, ∃i}`-free collapse (`exists_classical_equiv_of_isInqFree`), `?α`, value questions `λt`, dependence atoms `=(xs, y)` (`supports_depAtom_iff_modelsDep`), team-relation bijection `domTeamPairEquiv`. |
| §3 Theorem 3.1, Corollary 3.2, Definition 3.3, Theorem 3.4, Theorem 3.6 (lines 255–311, 324–355) | `Papers/arxiv_2603_08646/ExpressivityInqBT.lean` | `finitenessSentence`, four sub-team characterizations, Theorem 3.1 (`theorem1_finiteness`), Corollary 3.2 (`corollary1_not_fo_equiv`, `corollary1_not_fo_equiv_neg`), Definition 3.3 (`IsSatisfiabilityCompact`, `IsEntailmentCompact`), Theorem 3.4 (`corollary2_not_satisfiabilityCompact`, `corollary2_not_entailmentCompact`), `binRelLang`, `openPhi`, Theorem 3.6 (`theorem2_open_inqb_not_fo`). |
| §3 Theorem 3.5 (lines 313–321) | `Papers/arxiv_2603_08646/ArithmeticInqBTe.lean` | `paMinusClassical`, `finitePredecessorsSentence`, `arithCharSentence_categoricity`, Gödel coding `encodeInqBTeArith`, `isSigma_definable_in_arithmetic`, Theorem 3.5 (`corollary3_non_arithmetical_validities`). |
| §3 Theorem 3.7 (lines 357–411) | `Papers/arxiv_2603_08646/ComplexityInqBT/InCoNP.lean`, `Papers/arxiv_2603_08646/ComplexityInqBT.lean` | `vcLang`, `phiCoNP`, `FiniteVCTeam`, `inqBTCoNPLang`, `encodeFiniteVCTeam`, polynomial-time verifier `vcWitnessCheck`, `theorem3_inCoNP`, 3-SAT reduction `redThreeSATToVC`, `redThreeSATToVC_spec`, `theorem3_coNPHard`, `theorem3_non_trivial`. |
| §4 `InqBQ` & Proposition 4.1, Theorem 4.2 (lines 414–494) | `Papers/arxiv_2603_08646/InqBQ.lean`, `Papers/arxiv_2603_08646/InqBQTheorem4.lean` | `InqBQModel`, `InqBQSupports`, persistency/empty-state/flatness, `twoSortedLang`, `InqBQModel.toMSStructure`, translation-table equivalences, `phiAB`, Proposition 4.1 (`prop5_fullModel_finiteness`), `erratum_q_one_k_one_counterexample`, repaired EF lemma `modelK_elemEquiv_upTo_rank`, Theorem 4.2 (`theorem4_inqbq_not_twoSortedFO`). |
| Umbrella export | `Papers/arxiv_2603_08646.lean` | Publicly imports all seven submodules. |
