# Rings with Finitely Many Zero Divisors (`arXiv:2604.23423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of *Rings with Finitely Many Zero Divisors* by
Michael Kinyon (`arXiv:2604.23423v2`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external megatheorems or conditional hypotheses.

## Formalization Notes

All theorem, lemma, and proposition statements in `arXiv:2604.23423v2`
(`Ganesan.tex`, lines 1–120) hold as stated. We record one minor
subscript typo inside the first paragraph of the proof of Lemma 1.

### 1. Subscript Range in the Partition of $R$ in the Proof of Lemma 1 (`Ganesan.tex`, line 53, `arXiv:2604.23423v2`)

- **Source location**: `Ganesan.tex`, line 53 (`arXiv:2604.23423v2`), first paragraph of the proof of Lemma 1:
  > *"Let $z_1,\ldots,z_n$ be the $n$ left zero divisors. Set $c\coloneq z_1$ and choose $0\neq d\in R$ such that $cd = 0$. For each $x\in R$, $(xc)d = x(cd) = 0$, and thus $xc = 0$ or $xc = z_i$ for some $i = 1,\ldots,n$. Now let $A_0 = \{x\in R\,:\,xc=0\}$ and for each $i= 1,\ldots,n$, let $A_i = \{x\in R\,:\,xc=z_i\}$. Some $A_i$'s might be empty, but the nonempty sets in the family $\{A_0,A_1,\ldots,A_{n-1}\}$ form a partition of $R$."*
- **Explanation**: Because $z_1, \ldots, z_n$ are indexed by $i = 1, \ldots, n$ alongside $A_0 = \{x \in R : x c = 0\}$, the full fiber family has $n + 1$ sets $\{A_0, A_1, \ldots, A_n\}$ rather than $\{A_0, A_1, \ldots, A_{n-1}\}$. Whenever $A_n = \{x \in R : x c = z_n\}$ is nonempty, omitting $A_n$ leaves those elements uncovered. Notice that the second paragraph of the proof (`Ganesan.tex`, line 55) and the coset remark (`Ganesan.tex`, line 58, $\sum_{i=0}^n |A_i|$) already use all $n + 1$ fibers to deduce $|R| \le (n + 1)^2$, so Lemma 1 and its proof bound are completely unaffected.
- **Lean counterexamples (`Papers/arxiv_2604_23423/Errata.lean`, inside `namespace Papers.arxiv_2604_23423`)**:
  - On $R = \mathbb{Z}_4$ (`ZMod 4`, a finite commutative ring with unity having $n = 1 > 0$ left zero divisor $\{2\}$), the truncated family $\{A_0, \ldots, A_{n-1}\}$ reduces to $\{A_0\} = \{0, 2\}$ and omits $1 \in \mathbb{Z}_4$ for every enumeration $z : \mathrm{Fin}\,1 \simeq \mathrm{leftZeroDivisors}(\mathbb{Z}_4)$ (`Ring.truncatedKohUnion_zmod_four_ne_univ`, `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_four`).
  - On $R = \mathbb{Z}_9$ (`ZMod 9`, a finite commutative ring with unity having $n = 2 > 0$ left zero divisors $\{3, 6\}$, where $n - 1 = 1 > 0$ gives a nontrivial truncated range $\{A_0, A_1\}$), $2 \in \mathbb{Z}_9$ satisfies $2 \cdot 3 = 6$ and $2 \cdot 6 = 3$, so $2 \in A_2 \setminus (A_0 \cup A_1)$ for every enumeration $z : \mathrm{Fin}\,2 \simeq \mathrm{leftZeroDivisors}(\mathbb{Z}_9)$ (`Ring.truncatedKohUnion_zmod_nine_ne_univ`, `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_nine`).
  - More generally, for every prime $p$, $R = \mathbb{Z}_{p^2}$ (`ZMod (p ^ 2)`) has $n = p - 1 > 0$ left zero divisors, and the truncated union fails to cover $\mathbb{Z}_{p^2}$ for every bijection $z : \mathrm{Fin}\,(p - 1) \simeq \mathrm{leftZeroDivisors}(\mathbb{Z}_{p^2})$ (`Ring.truncatedKohUnion_zmod_sq_prime_ne_univ`).
- **Amended statement (`Papers/arxiv_2604_23423/Errata.lean`, inside `namespace Papers.arxiv_2604_23423`)**: Including $A_n$ (i.e., taking $A_0$ together with $A_i$ for all $i \in \mathrm{Fin}\,n$) covers $R$ (`Ring.iUnion_kohFibers_eq_univ`), and its nonempty members form a partition of $R$ (`Ring.isPartition_nonempty_kohFibers`).

## Source & Attribution

- **Title**: Rings with Finitely Many Zero Divisors
- **Author**: Michael Kinyon
- **Copyright**: Copyright © 2026 Michael Kinyon (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2604.23423 (`arXiv:2604.23423v2`, `Ganesan.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2604_23423/` (exported via `Papers/arxiv_2604_23423.lean`) together with `README.md` are an AI-generated formalization adapted from `arXiv:2604.23423v2`, translating and verifying its mathematical definitions, lemmas, theorems, propositions, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

Every definition, lemma, theorem, proposition, proof, and sharpness example in the compiled text of
`Ganesan.tex` (`arXiv:2604.23423v2`, lines 1–120) is formalized
unconditionally under standard Lean axioms:

1. **Main Theorem (Hirano's Theorem)**: Let $R$ be an associative ring (not necessarily commutative
   and not necessarily having a multiplicative identity, modeled on `NonUnitalRing R`) with
   $n > 0$ two-sided zero divisors (under the exclusive convention $0 \notin Z(R)$). Then $R$ is
   finite and $|R| \le (n + 1)^2$ (`Ring.finite_and_card_le_of_twoSidedZeroDivisors_ncard`,
   `Ring.finite_and_card_le_of_natCard_twoSidedZeroDivisors`).
2. **Lemma 1 (Koh's Theorem & Left-Annihilator Coset Decomposition)**: Any associative non-unital
   ring $R$ with $n > 0$ left (resp. right) zero divisors is finite and satisfies
   $|R| \le (n + 1)^2$ (`Ring.finite_and_card_le_of_leftZeroDivisors_ncard`,
   `Ring.finite_and_card_le_of_rightZeroDivisors_ncard`), together with the left-annihilator bound
   $|\mathrm{ann}_{\mathrm{L}}(c)| \le n + 1$ and the additive coset identity
   $\{x \in R \mid x c = z\} = x_0 + \mathrm{ann}_{\mathrm{L}}(c)$ whenever $x_0 c = z$
   (`Ring.leftAnnihilator_singleton_finite_and_card_le`,
   `Ring.fiber_mul_right_eq_vadd_leftAnnihilator`).
3. **Lemma 2 (Cancellation Equivalence)**: For any nonzero element $a$ in a
   `NonUnitalNonAssocRing R`, $a$ is not a right (resp. left) zero divisor if and only if $a$ is
   right (resp. left) regular, i.e. right (resp. left) cancellative
   (`Ring.not_isRightZeroDivisor_iff_isRightRegular`,
   `Ring.not_isRightZeroDivisor_iff_forall_mul_right_eq`, and left duals).
4. **Sharpness Witnesses**: For every prime $p$, $\mathbb{Z}_{p^2}$ (`ZMod (p ^ 2)`) has
   $n = p - 1 > 0$ two-sided zero divisors $\{p, 2p, \ldots, (p - 1)p\}$ and order
   $p^2 = (n + 1)^2$ (`ZMod.twoSidedZeroDivisors_sq_prime`,
   `ZMod.ncard_twoSidedZeroDivisors_sq_prime`). In addition, the order-$4$ non-unital,
   noncommutative first-column subring of $M_2(\mathbb{F}_2)$ achieves $(1 + 1)^2 = 4$ with $n = 1$
   two-sided zero divisor (`Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two`).
5. **Final Proposition & Small Noncommutative Unital Rings**: Up to ring isomorphism, the unique
   noncommutative ring with unity of order at most $9$ is the order-$8$ ring $T_2(\mathbb{F}_2)$ of
   $2 \times 2$ upper-triangular matrices over $\mathbb{F}_2$
   (`Ring.nonempty_ringEquiv_upperTriangular_of_card_le_nine`), which has $5$ two-sided zero
   divisors (`Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two`).
   Consequently, every ring with unity with $1$ or $2$ two-sided zero divisors is commutative
   (`Ring.mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two`,
   `Ring.commRingOfTwoSidedZeroDivisorsNcardEqOneOrTwo`).

## Source-to-Module Mapping

All paper-specific definitions, lemmas, and theorems are scoped inside
`namespace Papers.arxiv_2604_23423`.

| Source item (`Ganesan.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Zero-divisor conventions & subrings (lines 34–36, 69, 79) | `Papers/arxiv_2604_23423/Defs.lean` | `Ring.IsLeftZeroDivisor`, `Ring.IsRightZeroDivisor`, `Ring.IsTwoSidedZeroDivisor`, `Ring.leftZeroDivisors`, `Ring.rightZeroDivisors`, `Ring.twoSidedZeroDivisors`, `Ring.rightMulSubring`, `Ring.rightMulSubringEquivOfIsRightRegular`, `Matrix.upperTriangularSubringFinTwoEquiv`, `Matrix.firstColumnSubring` |
| Sharpness on $\mathbb{Z}_{p^2}$ (line 37) | `Papers/arxiv_2604_23423/KohAndHirano.lean` | `ZMod.twoSidedZeroDivisors_sq_prime`, `ZMod.ncard_twoSidedZeroDivisors_sq_prime`, `Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two` |
| Lemma 1 (`\label{Lem:koh}`, lines 47–58) | `Papers/arxiv_2604_23423/KohAndHirano.lean` | `Ring.finite_and_card_le_of_leftZeroDivisors_ncard`, `Ring.finite_and_card_le_of_rightZeroDivisors_ncard`, `Ring.leftAnnihilator_singleton_finite_and_card_le`, `Ring.fiber_mul_right_eq_vadd_leftAnnihilator` |
| Proof partition note in Lemma 1 (line 53) | `Papers/arxiv_2604_23423/Errata.lean` | `Ring.iUnion_kohFibers_eq_univ`, `Ring.isPartition_nonempty_kohFibers`, `Ring.truncatedKohUnion_zmod_four_ne_univ`, `Ring.truncatedKohUnion_zmod_nine_ne_univ`, `Ring.truncatedKohUnion_zmod_sq_prime_ne_univ` |
| Lemma 2 (`\label{Lem:canc}`, lines 62–64) | `Papers/arxiv_2604_23423/KohAndHirano.lean` | `Ring.not_isRightZeroDivisor_iff_isRightRegular`, `Ring.not_isLeftZeroDivisor_iff_isLeftRegular`, `Ring.not_isRightZeroDivisor_iff_forall_mul_right_eq`, `Ring.not_isLeftZeroDivisor_iff_forall_mul_left_eq` |
| Main Theorem (lines 30–32, proof line 69) | `Papers/arxiv_2604_23423/KohAndHirano.lean` | `Ring.finite_and_card_le_of_twoSidedZeroDivisors_ncard`, `Ring.finite_and_card_le_of_natCard_twoSidedZeroDivisors`, `Ring.image_val_rightZeroDivisors_rightMulSubring_eq` |
| Unital rings of order $\le 9$ & $T_2(\mathbb{F}_2)$ (line 79) | `Papers/arxiv_2604_23423/SmallRings.lean` | `Ring.nonempty_ringEquiv_upperTriangular_of_card_le_nine`, `Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two` |
| Final Proposition (lines 74–80) | `Papers/arxiv_2604_23423/Proposition.lean` | `Ring.mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two`, `Ring.commRingOfTwoSidedZeroDivisorsNcardEqOneOrTwo`, `Ring.mul_comm_of_natCard_twoSidedZeroDivisors_eq_one_or_two` |

## Verification

Build and audit from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_23423'
```
