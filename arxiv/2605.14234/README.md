# Group Theory of the Kolakoski Sequence (`arXiv:2605.14234`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following three minor statement discrepancies were identified while formalizing the compiled source `kolakoski.tex` (`arXiv:2605.14234`, submitted 2026-05-14). None affects the main structural theorems (`Theorem 1`, `Theorem 2`, `Corollary 2`, or `Theorem 3`).

### 1. Example 1: Third Run Length (`kolakoski.tex`, line 70)

- **Compiled source statement**:
  > Over $\{3, 4\}$, the run-length decoding of $(3, 2, 5, 1)$ starting with $4$ is
  > $$RLD^{3,4}(4, (3, 2, 5, 1)) = (4, 4, 4, 3, 3, 4, 4, 4, 4, 4,4, 3)$$
- **Note**: The third run-length input entry is $5$, so the third run consists of five $4$s (giving a sequence of length $3 + 2 + 5 + 1 = 11$), whereas the printed sequence contains six $4$s in that run (length $12$).
- **Lean counterexample & amended statement** ([`Automaton.lean`](Papers/arxiv_2605_14234/Automaton.lean)):
  - Counterexample: `Papers.arxiv_2605_14234.example1_rldNat_ne_paper` proves `rldNat 3 4 4 [3, 2, 5, 1] ≠ [4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 4, 3]`.
  - Amended equality: `Papers.arxiv_2605_14234.example1_rldNat` proves `rldNat 3 4 4 [3, 2, 5, 1] = [4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 3]`.

### 2. Remark 1: First-Coordinate Flip When Both $p$ and $q$ Are Even (`kolakoski.tex`, line 159)

- **Compiled source statement**:
  > It's fairly easy to see that this always occurs for automata $A^{p,q}_n$ with both $p$ and $q$ odd; while for automata with both $p$ and $q$ even, the state never changes.
- **Note**: When both $p$ and $q$ are even and $n \ge 1$, every single input letter $s \in \{p, q\}$ is even, so the first coordinate $x_1$ of the state flips to $\mathrm{Opp}(x_1)$ on every single input (while coordinates $x_2, \dots, x_n$ remain fixed because $RLD_1^{p,q}(x_1, s)$ has even length, and every input word of even length fixes the full state $x_{1:n}$).
- **Lean counterexample & amended statements** ([`Automaton.lean`](Papers/arxiv_2605_14234/Automaton.lean)):
  - Counterexample: `Papers.arxiv_2605_14234.exists_even_even_state_changes` exhibits positive even parameters $p = 2, q = 4$, depth $n = 3$, state $(2, 2, 2)$, and single-letter input $[2]$ with `automatonNat 2 4 [2, 2, 2] [2] = [4, 2, 2] ≠ [2, 2, 2]`.
  - Repaired characterization: `automatonVec_singleton_of_even_even_head` proves that coordinate $1$ flips on every single input; `automatonVec_singleton_of_even_even_tail` proves that coordinates $\ge 2$ are fixed on every single input; and `automatonVec_pair_of_even_even` proves that the full state is preserved by any two-letter (and hence any even-length) input.

### 3. Lemma 6: Lower Bound $v > 1$ for Cycle Doubling Under Squaring (`kolakoski.tex`, line 719)

- **Compiled source statement**:
  > An element $s$ has $m$ cycles of length $2^v$, $v>0$ iff $s^2$ has $2m$ cycles of length $2^{v-1}$. Further, it suffices to consider cycles in $s^2_{LL}$, $s^2_{LR}$, $s^2_{RL}$, $s^2_{RR}$.
- **Note**: The cycle-count identity $C_{s^2}(2^{v-1}) = 2 C_s(2^v)$ holds for $v > 1$ ($v \ge 2$), not $v = 1$. When $v = 1$, each $2$-cycle of $s$ splits into two fixed points ($1$-cycles) of $s^2$, while any existing fixed point of $s$ remains a fixed point of $s^2$: hence $C_{s^2}(1) = C_s(1) + 2 C_s(2)$, which differs from $2 C_s(2)$ whenever $s$ has at least one fixed point. In the proof of Theorem 3 (`kolakoski.tex`, lines 774 and 790), Lemma 6 is applied only to orbits of length $2^{\lceil n/2 \rceil}$ for odd $n \ge 3$, where $v = \lceil n/2 \rceil \ge 2$, so Theorem 3 is unaffected.
- **Lean counterexamples & amended statements** ([`Orbits.lean`](Papers/arxiv_2605_14234/Orbits.lean)):
  - Counterexamples on genuine elements of $\mathcal{K}_n^{1,2}$:
    - `Papers.arxiv_2605_14234.lemma6_counterexample_kgroup_one` shows that $1 \in \mathcal{K}_3^{1,2}$ has $0$ cycles of length $2$, while $1^2 = 1$ has $8 \ne 2 \cdot 0$ cycles of length $1$.
    - `Papers.arxiv_2605_14234.lemma6_counterexample_kgroup_nonid` shows that the non-identity element $s = ([1]_4 [2]_4)^2 \in \mathcal{K}_4^{1,2}$ (induced by the input sequence $(1, 2, 1, 2)$) has $4$ cycles of length $2$ and $8$ fixed points, while $s^2 = 1$ has $16 \ne 2 \cdot 4$ cycles of length $1$.
  - Amended identities: `cycleEncard_sq_some_one` proves $C_{\sigma^2}(1) = C_\sigma(1) + 2 C_\sigma(2)$ for every permutation $\sigma$ of a finite type, and `lemma6_repaired` / `lemma6_repaired_iff` prove the exact four-subtree squaring equivalence for all $v \ge 2$.

## Source & Attribution

- **Title**: *Group Theory of the Kolakoski Sequence*
- **Author(s)**: Noah MacAulay
- **Copyright**: Copyright © 2026 Noah MacAulay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14234 (`arXiv:2605.14234v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, concrete examples, and diagrams in `kolakoski.tex` (`arXiv:2605.14234`, submitted 2026-05-14). Every proved declaration is verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Two open conjectures stated in the paper are defined as explicit `Prop` predicates rather than axioms, together with unconditional proofs for small depths:
- `Papers.arxiv_2605_14234.EqualSubgroupsConjecture` (Conjecture 1, $\mathcal{J}_n^{p,q} = \mathcal{K}_n^{p,q}$ for $p + q$ odd and $n \ge 1$), proved unconditionally at $n = 1, 2, 3$ (`KGroup_eq_JGroup_one`, `KGroup_eq_JGroup_two`, `KGroup_eq_JGroup_three`).
- `Papers.arxiv_2605_14234.ShenOrbitConjecture` (Shen's conjecture that $A_n^{1,2m}(-, [1])$ has an orbit of maximal length $2^{\lceil n/2 \rceil}$ through $(1, \dots, 1)$ for all $m \ge 1$ and odd $n$), proved unconditionally at $n = 1$ for all $m \ge 1$ (`shenOrbitConjecture_one`) and at $m = 1, n = 3$ (`shenOrbitConjecture_three`), while existence of an orbit of maximal length for all $m \ge 1$ and odd $n$ is proved unconditionally in `shen_partial_exists_max_orbit`.

Three minor statement discrepancies in `kolakoski.tex` (Example 1, Remark 1, and Lemma 6) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_14234.lean`](Papers/arxiv_2605_14234/) | Umbrella export | Public re-export of all five submodules |
| [`Automaton.lean`](Papers/arxiv_2605_14234/Automaton.lean) | Sections 2 & 3.1–3.2 | `rld`, `iterRld`, `oppEnd`, `automatonVec`, `iterRld_append_of_pos` (Prop. 1), `iterRld_eq_flatMap` (Cor. 1), `automatonPerm` (Lemma 1), `automatonTreeAut`, `genP`, `genQ`, `KGroup`, `mem_KGroup_iff_exists_input`, `figure1_automaton_3_1_2` |
| [`DihedralStructure.lean`](Papers/arxiv_2605_14234/DihedralStructure.lean) | Sections 3.2 & 4 | `Dih`, `phiDih`, `psiVal`, `deltaVal`, `IsInJ`, `isInJ_even_iff` (Eq. 4), `JGroup` / `psiHom` / `deltaHom` (Thm. 1), `psiVal_mod_half` (Lemma 2), `psiModTwo_eq_add` |
| [`SubgroupAndOrder.lean`](Papers/arxiv_2605_14234/SubgroupAndOrder.lean) | Sections 3.3–3.4 | `yElem`, `theorem2_mem_psiVal_deltaVal` (Thm. 2), `KGroup_le_JGroup`, `EqualSubgroupsConjecture` (Conj. 1), `deltaHom_surjective` (Lemma 3), `natCard_JGroup_recurrence` (Lemma 4), `natCard_JGroup_eq_two_pow_ceil` (Cor. 2), `jGroupExp_table` |
| [`LimitGroup.lean`](Papers/arxiv_2605_14234/LimitGroup.lean) | Section 3.5 | `DihTwoAdic`, `phiDihTwoAdic`, `TreeAutOp`, `IsInJInfty`, `psiInfty_deltaInfty_unique`, `JInftySubgroup`, `psiInftyHom`, `deltaInftyHom`, `restrictInf_mem_JInfty` |
| [`Orbits.lean`](Papers/arxiv_2605_14234/Orbits.lean) | Section 4 | `permOfAutOp`, `ShenOrbitConjecture`, `all_orbit_lengths_pow_two` (Lemma 5), `lemma6_repaired` (Lemma 6), `automaton_orbit_length_le_pow_ceil` (Cor. 3), `theorem3_jGroup` & `theorem3_automaton` (Thm. 3), `shen_partial_exists_max_orbit` |
