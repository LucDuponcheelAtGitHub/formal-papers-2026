# Impartial Combinatorial Games and the Nuclear Escalation Ladder (`arXiv:2606.29015`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Arnav Garg**, *"Impartial Combinatorial Games and the Nuclear Escalation Ladder"* (`arXiv:2606.29015`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Impartial Combinatorial Games and the Nuclear Escalation Ladder*
- **Author(s)**: Arnav Garg
- **Copyright**: Copyright © 2026 Arnav Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29015 (`arXiv:2606.29015v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formal definition, remark, lemma, theorem, corollary, worked example, and conjecture in `arXiv:2606.29015` (Sections 3–7; Sections 1–2 and 8–9 are expository prose) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero axiomatized external pillars and zero unproved hypotheses:

- **Escalation ladder model, firebreaks, and game extensions** (`Defs.lean`):
  - Reindexing rungs $n \in \{0, \dots, N\}$ by threshold distance $r = N - n$ induces an explicit directed-graph isomorphism (`singleTheaterRungIso`) between the upward rung-escalation game (`singleTheaterRungGame`) and the bounded subtraction game (`singleTheaterGame`) with step set $S = \{1, \dots, m\}$, agreeing in both normal and misère play with the unbounded subtraction game (`singleTheaterSubtractionGame`) on $\mathbb{N}$.
  - Multi-theater disjunctive sums (`multiTheaterGame` and `multiTheaterSubtractionGame`), state-dependent firebreak restrictions (`firebreakGame` and `firebreak_stability_flip_witness`), partizan asymmetric escalation pre-games (`partizanSubtractionPGame` on `SetTheory.PGame`), and loopy de-escalation digraphs (`deescalationDigraph`).
- **Single-ladder misère periodicity and design corollaries** (`SingleLadder.lean`):
  - **Theorem 4.1**: In the single-theater misère escalation game with $S = \{1, \dots, m\}$ ($m \ge 1$), the $\mathcal{P}$-positions are $\{r \ge 0 \mid r \equiv 1 \pmod{m + 1}\}$, equivalently $N - n \equiv 1 \pmod{m + 1}$ in rung coordinates (`deterrence_periodicity_distance_unbounded`, `deterrence_periodicity_distance`, `deterrence_periodicity_rung`).
  - **Corollary 4.2 & Remark 4.3**: Status-quo stability at $n = 0$ holds iff $N \equiv 1 \pmod{m + 1}$ (`statusQuo_isMiserePPosition_iff`), flips under unit ladder lengthening $N \mapsto N + 1$, and is non-monotone in $m$.
  - **Examples 4.4–4.6 & Section 4.3**: Complete rung tables for $(m, N) \in \{(1, 12), (2, 10), (3, 12)\}$, analysis of non-contiguous sets $S = \{1, 3\}$ and $S = \{1, 4\}$ (`subtractionGame_pair_one_four_not_single_congruence`), and Guy–Smith ultimate periodicity for arbitrary finite escalation sets.
- **Multi-theater normal-play Nim-sum stability** (`MultiTheater.lean`):
  - **Lemma 5.1**: Component normal-play Grundy values $G_i(r) = r \bmod (m_i + 1)$, lower-value reachability for every $v < G_i(r)$, and Grundy non-preservation along legal moves.
  - **Theorem 5.2 & Remark 5.3**: A joint state $(r_1, \dots, r_k)$ is a normal-play $\mathcal{P}$-position iff $\bigoplus_{i=1}^k G_i(r_i) = \bigoplus_{i=1}^k (r_i \bmod (m_i + 1)) = 0$, together with proofs that joint stability factors through neither additive distance/Grundy sums nor extremal single-theater escalation.
  - **Example 5.4**: Europe ($N_1 = 10, m_1 = 2$) and Pacific ($N_2 = 8, m_2 = 3$) Grundy tables and exact characterization of the two winning moves from $(7, 6)$ to $(5, 6)$ and $(7, 5)$.
- **Misère sums, unconditional tractability, and the $m = 2$ misère quotient** (`MisereQuotient.lean`):
  - **Example 6.1**: At joint state $(1, 1)$ for two theaters with $S = \{1, 2\}$, the normal-play Nim-sum is $1 \oplus 1 = 0$ (normal-play $\mathcal{P}$-position), whereas backward induction yields a misère $\mathcal{N}$-position.
  - **Conjecture 6.2**: Both parts are proved unconditionally under standard Lean axioms. Because single-theater subtraction with contiguous step set $S = \{1, \dots, m\}$ is misère-tame, its Plambeck–Siegel misère quotient is finite for every $m$ (`finite_misereQuotient_singleTheaterSubtractionGame`, `finite_misereQuotient_singleTheaterGame`), and multi-theater misère stability is decidable and determined by the monoid product in that finite commutative quotient.
  - **Theorem 6.3**: For $S = \{1, 2\}$, the Plambeck–Siegel misère quotient is proved isomorphic as a monoid (`misereQuotientTwoEquivPresented`) to `PresentedMonoid` $\langle a, b \mid a^2 = 1,\, b^3 = b,\, ab = ba \rangle$ of cardinality $6$ (`card_misereQuotientTwo`), with pairwise-distinct elements $\{1, a, b, ab, b^2, ab^2\}$, loss set $\mathcal{P} = \{a, b^2\}$ (`misereLossSetTwo_eq`), nontrivial idempotent $b^2$ witnessing that the quotient is not a group, universal property in `CommMonoid`, full backward-induction outcome law $f(p, q)$ and $5 \times 5$ table, unrestricted mod-$3$ heap interchangeability for all $r \in \mathbb{N}$, and bounded-ladder isomorphism for all $N \ge 2$.

## Module Mapping

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Reindexing, Section 3 (`def:single`, `rem:terminal`, `def:multi`), Section 7 (`sec:extensions`) | `Papers/arxiv_2606_29015/Defs.lean` | Ladder reindexing, single/multi-theater games, firebreaks, presentation relations, partizan and loopy extensions |
| Section 4 (`thm:A`, `cor:Aprime`, `rem:design`, `ex:m1`–`ex:m3`, Sec 4.3) | `Papers/arxiv_2606_29015/SingleLadder.lean` | Single-ladder deterrence periodicity, status-quo stability, worked tables, non-contiguous escalation sets, Guy–Smith periodicity |
| Section 5 (`lem:grundy`, `thm:B`, `rem:normal`, `ex:twotheater`) | `Papers/arxiv_2606_29015/MultiTheater.lean` | Component Grundy values, multi-theater Nim-sum stability, non-additivity/non-dominance, Europe–Pacific example |
| Section 6 (`ex:counter`, `conj:C`, `thm:misere2`) | `Papers/arxiv_2606_29015/MisereQuotient.lean` | Misère Nim-sum counterexample, finiteness and decidability of contiguous misère quotients, order-six monoid $\langle a, b \mid a^2 = 1,\, b^3 = b \rangle$ |
| Reusable misère & subtraction game theory | `PaperLib/Combinatorics/ImpartialGame/{Misere,MisereGrundy,MisereQuotient,Subtraction}.lean` | Misère kernels, forward-closed Grundy transfer, multiset sums, Plambeck–Siegel quotients, Bouton–Plambeck tame theory, subtraction games, Guy–Smith periodicity |
| Paper umbrella | `Papers/arxiv_2606_29015.lean` | Re-exports all paper modules under `namespace Papers.arxiv_2606_29015` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_29015'
lake exe axioms --module 'Papers.arxiv_2606_29015'
```
