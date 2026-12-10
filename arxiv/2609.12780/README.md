# A 4AP-Free Permutation of the Positive Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of **Boon Suan Ho**, *"A 4AP-free permutation of the positive integers"* (`arXiv:2609.12780v1`). Every definition, algorithm, lemma, theorem, and explicit prefix computation in the compiled source (`4ap.tex`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, external pillar assumptions, or conditional hypotheses.

## Source & Attribution

- **Title**: *A 4AP-free permutation of the positive integers*
- **Author**: Boon Suan Ho
- **Copyright**: Copyright © 2026 Boon Suan Ho (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2609.12780v1 (`arXiv:2609.12780v1`, posted 2026-09-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_12780.lean` and `Papers/arxiv_2609_12780/*.lean`) and companion markdown files (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2609.12780v1`, translating and formalizing the mathematical definitions, recursive procedures, lemmas, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Overview

Davis, Entringer, Graham, and Simmons (1977) showed that every permutation of the positive integers $\mathbb{N}^+$ contains a three-term arithmetic progression as a subsequence, constructed a permutation avoiding five-term arithmetic progressions, and asked whether $\mathbb{N}^+$ admits a permutation avoiding four-term arithmetic progressions (4APs). Ho (`arXiv:2609.12780v1`) resolves this question by constructing an explicit computable 4AP-free permutation on $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ and shifting values by $+1$ to obtain a 4AP-free permutation of $\mathbb{N}^+$.

The construction proceeds in four stages:

1. **The binary least-significant-bit order $\triangleleft$ (`Nat.bitsLt`)**: Distinct natural numbers $m, n$ are compared at the smallest binary bit index $k$ where they differ, with $m \triangleleft n$ iff bit $k$ of $m$ is $1$ and bit $k$ of $n$ is $0$. Under $\triangleleft$, all odd numbers precede all even numbers, both parity classes are order-isomorphic to $(\mathbb{N}, \triangleleft)$ via $x \mapsto 2x + 1$ and $x \mapsto 2x$, and $0$ is the greatest element. Neither $\triangleleft$ nor its dual contains a three-term arithmetic progression, and every four-term arithmetic progression $a, b, c, d$ satisfies $a \triangleleft b \iff c \triangleleft d$.
2. **Prefix completions and base safety (Lemma 1)**: For a duplicate-free finite word $P$, its completion $\mathcal{C}(P)$ (`Nat.bitsCompletionLt P`) places $P$ first in word order followed by $\mathbb{N} \setminus P$ ordered by $\triangleleft$. A word $P$ is *safe* (`Nat.IsSafeBitsWord P`) if it has no repeated entries and $\mathcal{C}(P)$ is 4AP-free. Every finite set listed in reverse $\triangleleft$-order (`Finset.reverseBitsWord`) is safe (`Finset.isSafeBitsWord_reverseBitsWord`).
3. **Recursive safe extension (Algorithm 1 and Lemma 2)**: Any safe word $P$ extends via a deterministic computable recursion (`Nat.extendBitsWord P T`, inducting on the largest entry of $P$) to a safe word $Q = P\,O\,E$ containing any prescribed finite target set $T \subset \mathbb{N}$: first extending the normalized even subword $P_0$ to cover the even targets, and then extending the normalized odd subword $P_1$ to cover both the odd targets and all $x < \max E$ so that every unused odd integer $y \le 2x$ precedes every unused even integer $x$ in $\mathcal{C}(Q)$.
4. **Iterated prefixes and computable limit permutation (Main Theorem)**: Starting from $P^{(0)} = []$ and setting $P^{(n+1)} = \mathrm{Extend}(P^{(n)}, \{n\})$ (`Nat.fourAPFreePrefix`) produces an exhausting nested chain of safe prefixes whose union defines a computable 4AP-free permutation `Nat.fourAPFreePerm : Equiv.Perm ℕ` beginning $0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, \dots$. Conjugating with `Nat.succPNatEquiv` yields the computable 4AP-free permutation `PNat.fourAPFreePerm : Equiv.Perm ℕ+` beginning $1, 2, 4, 3, 12, 8, 16, 10, 6, 7, 5, \dots$.

## Module Mapping

| Source section (`4ap.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Main theorem setup, 4AP-free orders, prefix completions, and prefix-chain permutations (lines 71–84, 123–125, 318–331, 351–354) | `Papers/arxiv_2609_12780/ProgressionOrder.lean` | `Nat.IsThreeAPFreeOrder`, `Nat.IsFourAPFreeOrder`, `Nat.orderCompletionLt`, `Equiv.Perm.IsFourAPFreeNat`, `Equiv.Perm.IsFourAPFreePNat`, `Equiv.Perm.liftPNat`, `Nat.permOfPrefixChain`, `Nat.isFourAPFreeNat_permOfPrefixChain` |
| Binary order $\triangleleft$, self-similarity, 3AP-freeness, pair equivalence `(1)`, and reverse-sorted finite sets (lines 86–121, 134–140) | `Papers/arxiv_2609_12780/BitsOrder.lean` | `Nat.bitsLt`, `Nat.bitsLtBool`, `Nat.instIsStrictTotalOrderBitsLt`, `Nat.bitsLt_of_odd_of_even`, `Nat.bitsLt_two_mul_iff`, `Nat.bitsLt_two_mul_add_one_iff`, `Nat.not_bitsLt_threeAP`, `Nat.bitsLt_iff_of_fourAP`, `Finset.reverseBitsWord` |
| Safe words, Lemma 1 (`lem:base`), Algorithm 1 (`alg:extend`), mixed-parity precedence `(2)`, and Lemma 2 (`lem:extend`) (lines 123–313) | `Papers/arxiv_2609_12780/SafeExtension.lean` | `Nat.bitsCompletionLt`, `Nat.IsSafeBitsWord`, `Finset.isSafeBitsWord_reverseBitsWord`, `Nat.evenSubword`, `Nat.oddSubword`, `Nat.extendBitsWord`, `Nat.bitsCompletionLt_extendBitsWord_of_odd_of_even_of_le`, `Nat.isSafeBitsWord_extendBitsWord`, `Nat.exists_safeBitsWord_extension` |
| Iterated safe prefixes $P^{(n)}$, explicit computable permutations of $\mathbb{N}$ and $\mathbb{N}^+$, initial 11-term benchmarks, and Main Theorem (lines 71–80, 318–354) | `Papers/arxiv_2609_12780/FourAPFreePerm.lean` | `Nat.fourAPFreePrefix`, `Nat.fourAPFreePerm`, `Nat.isFourAPFreeNat_fourAPFreePerm`, `Nat.fourAPFreePrefix_five`, `PNat.fourAPFreePerm`, `PNat.isFourAPFreePNat_fourAPFreePerm`, `PNat.map_val_fourAPFreePerm_range_eleven`, `PNat.exists_isFourAPFreePNat`, `PNat.exists_perm_no_fourAP_subsequence`, `PNat.exists_perm_no_fourAP_strictMono` |
| Paper umbrella | `Papers/arxiv_2609_12780.lean` | Re-exports all four modules above |

## Related formalizations

- [https://github.com/boonsuan/4ap](https://github.com/boonsuan/4ap) — Independent Lean 4 formalization referencing arXiv:2609.12780.

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_12780
```
