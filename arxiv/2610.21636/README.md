# An Eventown Result for Multisets (`arXiv:2610.21636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Eventown Result for Multisets* by Anirban Banerjee and Abisek Dewan
(`arXiv:2610.21636v1`). Every definition, lemma, theorem, and extremal-family characterization in
the paper is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *An Eventown Result for Multisets*
- **Author(s)**: Anirban Banerjee and Abisek Dewan (Department of Mathematics and Statistics,
  IISER Kolkata, India)
- **Source**: https://arxiv.org/abs/2610.21636 (`arXiv:2610.21636v1`, 2026-10-15)
- **Copyright**: Copyright © 2026 Anirban Banerjee and Abisek Dewan, retained under the Creative
  Commons Attribution 4.0 International License.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source paper is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_21636/*.lean`)
  together with `README.md` constitute an AI-generated formalization adapted from the source
  preprint, translating its mathematical definitions, lemmas, theorems, and proofs into
  machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Overview

For nonnegative integers $m$ and $n$, a multiset on $[n] = \{1, \dots, n\}$ is called *$m$-bounded*
if each ground element occurs with multiplicity at most $m$. Identifying $m$-bounded multisets on
$[n]$ with multiplicity vectors $x = (x_1, \dots, x_n) \in \{0, 1, \dots, m\}^n$, the multiset
intersection cardinality is
$$I(x, y) = |x \cap y| = \sum_{i = 1}^n \min\{x_i, y_i\}.$$
A family $\mathcal{F} \subseteq \{0, 1, \dots, m\}^n$ is an *Eventown family* if $I(x, y)$ is even
for all $x, y \in \mathcal{F}$, and $E_m(n)$ denotes the maximum cardinality of an $m$-bounded
Eventown family on $[n]$.

This formalization establishes all results of `arXiv:2610.21636v1` on both multiplicity-vector
families (`Finset (Fin n → ℕ)`) and genuine multiset families (`Finset (Multiset (Fin n))`):

1. **Exact Maximum Cardinality (Theorem 1)**:
   $$E_m(n) = \begin{cases}
     (q + 1)^n, & m = 2q, \\
     \bigl((q + 1)^2 + 1\bigr)^{n / 2}, & m = 2q + 1,\ n\ \text{even}, \\
     (q + 1)\bigl((q + 1)^2 + 1\bigr)^{(n - 1) / 2}, & m = 2q + 1,\ n\ \text{odd}.
   \end{cases}$$
   In particular, $E_1(n) = 2^{\lfloor n / 2 \rfloor}$, recovering the classical Berlekamp–Graver
   Eventown theorem for sets.
2. **Extremal Characterization for Even $m = 2q$ (§3.1)**:
   The family $V_e^n = \{0, 2, \dots, 2q\}^n$ is the unique $2q$-bounded Eventown family of size
   $(q + 1)^n$.
3. **Extremal Characterization for Odd $m = 2q + 1 \ge 3$ (§3.2)**:
   Setting $\mathcal{A} = \{(0, 0)\} \cup \{1, 3, \dots, m\}^2$,
   $\mathcal{B} = \{(m, m)\} \cup \{0, 2, \dots, 2q\}^2$, and $k = \lfloor n / 2 \rfloor$, an
   $m$-bounded Eventown family attains $E_m(n)$ if and only if, up to a coordinate permutation in
   $S_n$, it equals $\mathcal{A}^t \times \mathcal{B}^{k - t} \times V_e^{n - 2k}$ for some
   $0 \le t \le k$. Moreover, these $k + 1$ families are pairwise non-isomorphic under coordinate
   permutations, yielding $\lfloor n / 2 \rfloor + 1$ extremal equivalence classes.
4. **Classical $m = 1$ Characterization and Non-Paired Witness (§1 & §1.2)**:
   For $m = 1$, extremal Eventown set families correspond bijectively to self-orthogonal subspaces
   of $\mathbb{F}_2^n$ of dimension $\lfloor n / 2 \rfloor$, and need not admit a paired product
   structure (demonstrated explicitly on $n = 7$ via the $[7, 3, 4]_2$ simplex code).

## Module Map

All public declarations live in `namespace Papers.arxiv_2610_21636`.

| Module | Paper Section(s) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_21636/Defs.lean` | Abstract, §1.1, §1.2, §2 (Lemma 2.2) | `IsMBounded`, `IsEventownFamily`, `boundedMultisetEquiv`, `IsMultisetEventown`, `multisetEventownMax`, `evenExtremalFamily`, `oddExtremalFamily`, `exists_perm_oddExtremalFamily_eq_iff`, `maxEvenExts_add_maxOddExts_le`, `exists_threshold_of_maxEvenExts_add_maxOddExts_eq` |
| `Papers/arxiv_2610_21636/LinearAlgebra.lean` | §1, §1.2, §2 (Lemma 2.1, Lemma 2.3) | `exists_disjoint_isInformationSet`, `exists_disjoint_card_eq_injective_restrict`, `exists_equiv_of_hammingNorm_eq`, `exists_equiv_of_hammingNorm_add_eq`, `IsSetEventown.card_le_two_pow_div_two`, `isSetEventown_and_card_eq_iff_exists_isSelfOrthogonal`, `exists_isSetEventown_card_eq_not_paired_fin_seven` |
| `Papers/arxiv_2610_21636/CountingAllowed.lean` | §2 (Lemma 2.3) | `card_le_of_isMultisetEventown_allowed`, `eq_permuteCoords_oddExtremalFamily_iff`, `isMultisetEventown_allowed_and_card_eq_iff` |
| `Papers/arxiv_2610_21636/Reduction.lean` | §1.1, §2 (Case I & Case II), §3.1 | `multisetEventownMax_le_two_pow_mul_div_two`, `evenCoordStep`, `evenCoordIter`, `IsMultisetEventown.card_le_even`, `multisetEventownMax_even`, `isMultisetEventown_and_card_eq_even_iff`, `oddCoordStep`, `oddCoordIter`, `eq_oddCoordStep_of_pairB`, `eq_oddCoordStep_of_pairA`, `oddCoordStep_eq_of_forall_even` |
| `Papers/arxiv_2610_21636/MainResults.lean` | Abstract, §1.2 (Theorem 1), §2 (Case II), §3.1–§3.2 | `IsMultisetEventown.card_le_odd`, `multisetEventownMax_odd`, `multisetEventownMax_odd_of_even`, `multisetEventownMax_odd_of_odd`, `multisetEventownMax_eq`, `multisetEventownMax_one`, `oddCoordIter_full_eq_self_of_card_eq`, `isMultisetEventown_and_card_eq_odd_iff`, `natCard_quotient_extremalEventown_odd`, `natCard_quotient_extremalEventown_even`, `isEventownFamily_and_card_eq_even_iff`, `isEventownFamily_and_card_eq_odd_iff` |

## Formalization Notes

- **Domain generality (`m, n : ℕ`)**: Section 1.1 of `arXiv:2610.21636v1` states positive integers
  $m$ and $n$; the formalization establishes all cardinality bounds (`multisetEventownMax_eq`,
  `IsMultisetEventown.card_le_even`, `IsMultisetEventown.card_le_odd`) and extremal
  characterizations for all nonnegative integers `m, n : ℕ` (including `m = 0` and `n = 0`, where
  the maximum family size is `1`).
- **Consistent parity-set notation in §3**: In Section 3 of the manuscript, the proof occasionally
  writes $V_0$ and $V_1$ for the even and odd multiplicity sets $V_e = \{0, 2, \dots, 2q\}$ and
  $V_o = \{1, 3, \dots, 2q + 1\}$; the formalization uses `evenMults q` and `oddMults q`
  consistently throughout.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2610_21636.Defs Papers.arxiv_2610_21636.LinearAlgebra Papers.arxiv_2610_21636.CountingAllowed Papers.arxiv_2610_21636.Reduction Papers.arxiv_2610_21636.MainResults
lake exe axioms --module Papers.arxiv_2610_21636.MainResults --module Papers.arxiv_2610_21636.CountingAllowed --module Papers.arxiv_2610_21636.Reduction --module Papers.arxiv_2610_21636.LinearAlgebra --module Papers.arxiv_2610_21636.Defs
```
