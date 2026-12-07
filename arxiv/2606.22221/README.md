# Panmagic Permutations and $N$-ary Groups (`arXiv:2606.22221`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Koshkin and Jaeho Lee, *"Panmagic permutations and $N$-ary groups"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer strictly to the compiled body of Sergiy Koshkin and Jaeho Lee, *"Panmagic permutations and $N$-ary groups"*, `arXiv:2606.22221` (`PrimPanMag.tex`, lines 1–585 before `\end{document}`). Each discrepancy is accompanied by a compiling Lean counterexample on canonical types satisfying all standing assumptions of the paper, together with the repaired Lean statement.

---

### 1. Main Anti-Diagonal Constant in Section 2

- **Source location**: `arXiv:2606.22221`, Section 2 (`PrimPanMag.tex`, line 189).
- **Note**: In defining broken diagonals ($i - j = \text{const}$) and broken anti-diagonals ($i + j = \text{const}$), line 189 writes *"The main diagonal/anti-diagonal is the one with the constant equal to $0$."* Under the convention identifying $S_n$ on $\{1, \dots, n\}$ with permutations of $\mathbb{Z}_n = \{0, 1, \dots, n - 1\}$ (replacing $0$ by $n$), the $1$-indexed main anti-diagonal $(1, n), (2, n - 1), \dots, (n, 1)$ satisfies $i + j \equiv 1 \pmod{n}$ rather than $i + j \equiv 0 \pmod{n}$. All operational formulas in Sections 2–3—namely $\phi(i) = n + 1 - i \equiv 1 - i$ (lines 187, 189), flipped points $\sigma(i) = n + 1 - i$ (line 198), and Theorem 1(ii) $\sigma(i) + i \equiv 1$ (lines 235, 246)—consistently use constant $1$.
- **Counterexample (`Permutations.lean`)**: `Papers.arxiv_2606_22221.antiDiagonal_zero_counterexample_five` constructs the permutation $\sigma = (1\,3\,2\,4)(5)$ ($0 \mapsto 0, 1 \mapsto 3, 2 \mapsto 4, 3 \mapsto 2, 4 \mapsto 1$ on `ZMod 5`) in the Polya dimension $n = 5$, proving `IsMagicPerm σ` (unique fixed point $0$, unique flipped point $2$ with $\sigma(2) = 1 - 2$) while its sum on the constant-$0$ anti-diagonal $i + j = 0$ is $3 \neq 1$.
- **Formalized statement**: `IsMagic` (`Permutations.lean`) uses the main anti-diagonal sum $\sum_{i} A_{-i, 1 + i}$ (equivalently $\sum_{i} A_{1 - i, i}$), matching $\phi(i) = 1 - i$ and Lionnet's criterion `isMagicPerm_iff_unique_preimage`.

---

### 2. Dihedral Subgroup Cardinality for $n = 1, 2$ (Section 3)

- **Source location**: `arXiv:2606.22221`, Section 3 (`PrimPanMag.tex`, following Equation (1)).
- **Note**: Section 3 remarks that all permutations $\kappa^i$ and $\phi\kappa^i$ ($0 \le i \le n - 1$) in $D_n = \langle \phi, \kappa \rangle$ are distinct, yielding $|D_n| = 2n$ and an isomorphism with the abstract dihedral group of order $2n$. This holds for $n \ge 3$, whereas for the degenerate dimensions $n = 1, 2$ the generators coincide ($\phi = \kappa = \mathrm{id}$ for $n = 1$, giving $|D_1| = 1$; and $\phi(i) = 1 - i \equiv i + 1 = \kappa(i) \pmod{2}$ for $n = 2$, giving $|D_2| = 2$).
- **Formalized statement (`Permutations.lean`)**: `dihedralGroupMulEquiv` and `natCard_dihedralPermSubgroup` explicitly require `3 ≤ n` for `D_n ≃* DihedralGroup n` and `Nat.card (dihedralPermSubgroup n) = 2 * n`, while the degenerate cardinalities for `n = 1` and `n = 2` are formalized separately.

---

### 3. Commutation Relations for $\psi$ in Dimension $n = 7$ (Section 4)

- **Source location**: `arXiv:2606.22221`, Section 4 (`PrimPanMag.tex`, line 283).
- **Note**: After establishing $\phi\psi = \psi\phi\kappa$ and $\kappa\psi = \psi\kappa^2$ for $\psi(i) = 3 - 2i$ in $n = 5$ (line 281), the next paragraph sets $\psi(i) = 3 - 2i$ in $n = 7$ and writes *"and the commutation relations for $\phi,\psi$ and $\kappa,\psi$ remain the same."* Because $(3 - 2i)$ is reduced modulo $7$ rather than $5$, the exponents of $\kappa$ change:
  - $\phi(\psi(i)) = 1 - (3 - 2i) = 2i - 2$, whereas $\psi(\phi(\kappa(i))) = 3 - 2(1 - (i + 1)) = 2i + 3$; at $i = 0$ these evaluate to $5$ and $3$ in $\mathbb{Z}_7$. The actual relation is $\phi\psi = \psi\phi\kappa^2$.
  - $\kappa(\psi(i)) = 4 - 2i$, whereas $\psi(\kappa^2(i)) = 3 - 2(i + 2) = -1 - 2i \equiv 6 - 2i$; at $i = 0$ these evaluate to $4$ and $6$ in $\mathbb{Z}_7$. The actual relation is $\kappa\psi = \psi\kappa^3$.
- **Counterexamples (`Examples.lean`)**: `Papers.arxiv_2606_22221.flipPerm_mul_psiSeven_ne` (`flipPerm 7 * psiSeven ≠ psiSeven * flipPerm 7 * shiftPerm 7`) and `Papers.arxiv_2606_22221.shiftPerm_mul_psiSeven_ne` (`shiftPerm 7 * psiSeven ≠ psiSeven * shiftPerm 7 ^ 2`).
- **Amended theorems (`Examples.lean`)**: `flipPerm_mul_psiSeven` ($\phi\psi = \psi\phi\kappa^2$) and `shiftPerm_mul_psiSeven` ($\kappa\psi = \psi\kappa^3$). All downstream conclusions in Section 4 (normality of $D_7$ in $\langle \psi, D_7 \rangle$, strict $4$-arity of $\psi D_7$ and $\psi^2 D_7$, and non-closure of $\psi D_7 \cup \psi^2 D_7$) remain valid.

---

### 4. Sign of the Conjugacy Shift Exponent (Section 6.2)

- **Source location**: `arXiv:2606.22221`, Section 6.2 (`PrimPanMag.tex`, line 383).
- **Note**: Line 383 states that every affine permutation $\pi_{a,b}$ with $a \neq 1$ satisfies $\sigma = \kappa^{-t}\pi_a\kappa^t$ with $t \equiv -(a - 1)^{-1}b \pmod{p}$. Expanding the composition gives
  $$(\kappa^{-t}\pi_a\kappa^t)(i) = a(i + t) - t = ai + (a - 1)t,$$
  so $(a - 1)t \equiv b \pmod{p}$ requires $t \equiv +(a - 1)^{-1}b \pmod{p}$ rather than $-(a - 1)^{-1}b$.
- **Counterexample (`CycleStructure.lean`)**: `Papers.arxiv_2606_22221.affPerm_conj_sign_counterexample_five` exhibits $p = 5$, $a = 3$, $b = 1$, where $t_{\text{paper}} = -(3 - 1)^{-1} \cdot 1 \equiv 2 \pmod{5}$ produces $\kappa^{-2}\pi_3\kappa^2 = \pi_{3,-1} \neq \pi_{3,1}$, whereas $t_{\text{corr}} = 3$ produces $\pi_{3,1}$.
- **Amended theorems (`CycleStructure.lean`)**: `affPerm_eq_conj_linPerm`, `affPerm_eq_conj_linPerm_nat`, and `isConj_affPerm_linPerm`. Because $\pi_{a,b}$ and $\pi_a$ remain conjugate, all downstream cycle-type results in Section 6.2 are unaffected.

---

### 5. Scope of the Odd-Order Clause in Lemma 1 (Section 6.2)

- **Source location**: `arXiv:2606.22221`, Section 6.2 (`PrimPanMag.tex`, lines 394–396, 405, Lemma 1).
- **Note**: Lemma 1 is explicitly introduced *"for any $n$,"* and asserts that when $\ord_n(a^2)$ is odd, one of $\ord_n(-a)$ and $\ord_n(a)$ equals $\ord_n(a^2)$ and the other equals $2\ord_n(a^2)$. While the even-order clause holds for every $n \in \mathbb{N}$ (`orderOf_eq_two_mul_orderOf_sq_of_even`), the odd-order clause assumes in its proof that $(a^{\ord_n(a^2)})^2 = 1$ forces $a^{\ord_n(a^2)} = \pm 1$ and that $-1 \not\equiv 1 \pmod{n}$. Both fail in general:
  1. In characteristic $2$ ($n = 2$, $a = 1$), $-1 = 1$, so $\ord_2(a^2) = \ord_2(a) = \ord_2(-a) = 1$.
  2. For composite moduli admitting nontrivial square roots of unity ($x^2 \equiv 1$ with $x \not\equiv \pm 1$), both $\ord_n(a)$ and $\ord_n(-a)$ can equal $2\ord_n(a^2)$—even for Polya dimensions and even for panmagic units.
- **Counterexamples (`CycleStructure.lean`)**:
  - `ord_neg_counterexample_two`: $n = 2$, $a = 1$ ($\ord_2(a^2) = 1$, $\ord_2(a) = \ord_2(-a) = 1$).
  - `ord_neg_counterexample_thirtyfive`: Polya dimension $n = 35$, $a = 6$ ($\ord_{35}(a^2) = 1$, $\ord_{35}(a) = \ord_{35}(-a) = 2$).
  - `ord_neg_counterexample_ninetyone`: Polya dimension $n = 91$, panmagic unit $a = 23$ ($\ord_{91}(a^2) = 3$, $\ord_{91}(a) = \ord_{91}(-a) = 6$).
- **Amended theorems (`CycleStructure.lean`)**: `orderOf_neg_of_odd_orderOf_sq` adds the exact necessary hypotheses $(-1 : (\mathbb{Z}/n\mathbb{Z})^\times) \neq 1$ and $\forall x,\, x^2 = 1 \to x = 1 \lor x = -1$, and `orderOf_neg_of_odd_orderOf_sq_prime` discharges them for all odd primes $p \ge 3$. Since Section 6.2 applies Lemma 1 only for primes $p \ge 5$, Theorem 6 and Corollary 5 remain completely valid.

---

### 6. Arity of $\pi_3 D_7$ in Section 7

- **Source location**: `arXiv:2606.22221`, Section 7 (`PrimPanMag.tex`, line 446).
- **Note**: Comparing $n = 5$ and $n = 7$, line 446 states: *"The quaternary coset $\psi D_7 = \pi_5 D_7$ does not [contain its inverses]; in fact, its inverses belong to the other ternary panmagic coset $\pi_3 D_7$."* While every element of $\psi D_7 = \pi_5 D_7$ indeed has its inverse in $\pi_3 D_7 = \psi^2 D_7$ (`inv_mem_psiSevenSqCoset_of_mem_psiSevenCoset`), the coset $\pi_3 D_7$ is strictly $4$-ary (quaternary), not ternary. Indeed, by Corollary 3, no affine panmagic coset of $D_7$ can be ternary since $7 \not\equiv 1 \pmod{4}$ ($\ord_7(3^2) + 1 = \ord_7(2) + 1 = 3 + 1 = 4$).
- **Counterexamples (`NaryPanmagic.lean`)**:
  - `not_isClosedUnderNaryMul_three_linPerm_three_seven` ($\pi_3 D_7$ is not closed under $3$-ary multiplication).
  - `not_isNarySubgroup_three_linPerm_three_seven` ($\pi_3 D_7$ is not a $3$-ary subgroup of $S_7$).
  - `not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven` (no affine panmagic coset of $D_7$ is a $3$-ary subgroup).
- **Amended theorems (`NaryPanmagic.lean`)**: `psiSevenSqCoset_eq_leftCoset_linPerm_three`, `isNarySubgroup_four_linPerm_three_seven`, and `isStrictlyNary_four_linPerm_three_seven` establish that $\pi_3 D_7 = \psi^2 D_7$ is strictly $4$-ary.

## Source & Attribution

- **Title**: *Panmagic permutations and N-ary groups*
- **Author(s)**: Sergiy Koshkin, Jaeho Lee
- **Copyright**: Copyright © 2026 Sergiy Koshkin, Jaeho Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22221 (`arXiv:2606.22221v1`); DOI: https://doi.org/10.46787/pump.v8i.4862; PUMP Journal of Undergraduate Research, 8 (2025), 195-212
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `PrimPanMag.tex`, lines 1–585 (stopping strictly at `\end{document}`, excluding trailing revision notes).
- **Coverage**: All formal mathematical definitions, propositions, theorems, corollaries, and concrete examples in Sections 2–7 of `arXiv:2606.22221` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms. Section 1 (Introduction) and Section 8 (Conclusions and open problems) consist of historical context, literature survey, and open-problem remarks outside the proved core.
- **Standalone algebraic & number-theoretic infrastructure**: General results developed alongside this formalization reside in:
  - [`PaperLib/GroupTheory/Subgroup/NarySubgroup.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Subgroup/NarySubgroup.lean) — `N`-ary closure, `N`-ary subgroups, Dörnte skew-inverse equivalence, strict arity, `naryPow`, Post associates, Post covers, the finite `N`-ary subgroup theorem, the Post coset theorem (and additive `@[to_additive]` counterparts), and concrete witnesses.
  - [`PaperLib/NumberTheory/ArithmeticFunction/SchemmelTotient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/SchemmelTotient.lean) — Schemmel's `k`-totient function `Nat.schemmelTotient`, Chinese Remainder multiplicativity, prime-power and Euler-product formulas, positivity/parity criteria, and exact counts at `k = 3`.

## Module Structure & Source Mapping

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2606_22221.lean`](Papers/arxiv_2606_22221/) | Umbrella | Re-exports all six paper modules below. |
| [`Permutations.lean`](Papers/arxiv_2606_22221/Permutations.lean) | Sections 2–3 | `flipPerm`, `shiftPerm`, `permMatrix`, `IsSemimagic`, `IsMagic`, `IsPanmagic`, `dihedralPermSubgroup`, `dihedralGroupMulEquiv` (`3 ≤ n`), `natCard_dihedralPermSubgroup` (plus `n = 1, 2` cardinalities), dihedral invariance of panmagic matrices, Lionnet's arithmetic criteria (`isDihedralPerm_iff_sub_or_add_const`, `isMagicPerm_iff_unique_preimage`, `isPanmagicPerm_iff_injective_sub_add`), Polya's dimension theorem (`exists_isPanmagicPerm_iff`, `IsPolyaDim`), and the `n = 5` counterexample `antiDiagonal_zero_counterexample_five`. |
| [`Examples.lean`](Papers/arxiv_2606_22221/Examples.lean) | Section 4 | Explicit permutations `psiFive`, `psiSeven` and cosets `psiFiveCoset`, `psiSevenCoset`, `psiSevenSqCoset`; Thompson's `5 × 5` spanning theorem (`span_permMatrix_psiFiveCoset_eq`), unique linear relation (`linear_relation_psiFiveCoset_unique`), `9`-element bases and `finrank_panmagicSquareSubmodule_five = 9`; commutation relations in `S₅` and `S₇`; strict `3`-ary (`n = 5`) and strict `4`-ary (`n = 7`) subgroup structure; full exhaustion of panmagic permutations in `S₅` and `S₇`; non-closure of the `S₇` panmagic union for all `N ≥ 2`; normality of `D_n` in the Post covers for `n = 5, 7`. |
| [`Affine.lean`](Papers/arxiv_2606_22221/Affine.lean) | Section 5 | `affPerm`, `linPerm`, `affinePermSubgroup`, faithful realizations via `TauCeti.AffineGroup (ZMod n)` and `2 × 2` upper-triangular matrix units (`affineGroupMulEquiv`, `affineMatrixMulEquiv`), unit criteria (`IsDihedralUnit`, `IsPanmagicUnit`), Polya converse witnesses (`linPerm_two_isPanmagicPerm`, `linPerm_three_isPanmagicPerm`) and divisibility obstruction (`not_isPanmagicUnit_of_dvd`), normality and exact normalizer theorem (`normalizer_dihedralPermSubgroup` for `3 ≤ n`), and Euler/Schemmel totient cardinality and Euler-product formulas (`natCard_affinePermSubgroup`, `natCard_panmagicUnits`, `natCard_panmagicUnits_prime`, `natCard_affinePanmagicPerm`). |
| [`PrimeArity.lean`](Papers/arxiv_2606_22221/PrimeArity.lean) | Section 6.1 | Primitive roots in `(ZMod p)ˣ` (`exists_primitiveRoot_units_zmod`), panmagic/dihedral dichotomy (`isPanmagicPerm_or_mem_dihedral_and_eq_linPerm_pow_mul_shiftPerm_pow`), global `(p + 1) / 2`-ary theorem (`primeTheory`), local strict-arity theorem `primeStrictArity` (`N = orderOf (a ^ 2) + 1`), arithmetic progression existence criterion `exists_isAffinePanmagicCoset_isStrictlyNary_iff` (`p = 2 * (N - 1) * k + 1`) and `4k + 1` ternary specialization, plus concrete witnesses at `p = 5` and `p = 13`. |
| [`CycleStructure.lean`](Papers/arxiv_2606_22221/CycleStructure.lean) | Section 6.2 | Affine-to-linear conjugacy (`affPerm_eq_conj_linPerm`, `affPerm_conj_sign_counterexample_five`), uniform cycle-type theorem (`primeCycleTypes`), order-parity lemma (`orderOf_eq_two_mul_orderOf_sq_of_even`, `orderOf_neg_of_odd_orderOf_sq`, `orderOf_neg_of_odd_orderOf_sq_prime`) with counterexamples at `n = 2`, `35`, `91`, one-or-two cycle-type dichotomy (`oneCycle`), absence of transpositions (`not_isSwap_of_isPanmagicPerm_of_mem_affine`), parity of `flipPerm` (`sign_flipPerm_of_odd`), and the `p = 4k + 1` equivalences (`four_k_add_one_tfae`, `four_k_add_one_tfae_affine`) with witnesses at `p = 5, 7`. |
| [`NaryPanmagic.lean`](Papers/arxiv_2606_22221/NaryPanmagic.lean) | Section 7 | Skew-inverse equivalence (`isNarySubgroup_iff_skew`), binary collapse (`isNarySubgroup_iff_exists_subgroup_of_one_mem`), concrete ternary subgroups (`ℤ`, odd permutations in `S_n` for `2 ≤ n`, `ℂˣ` purely imaginary units), `n = 5` vs `n = 7` inverse/skew structure and refutation of ternary `π_3 D_7` (`isStrictlyNary_four_linPerm_three_seven`, `not_exists_isAffinePanmagicCoset_isNarySubgroup_three_seven`), finite `N`-ary subgroup theorem (`finite_isClosedUnderNaryMul_isNarySubgroup`), Post coset theorem (`postCoset_isNarySubgroup`), quotient-order strict arity (`isStrictlyNary_eq_orderOf_quotient_add_one`), and prime-dimension `N`-ary panmagic packaging (`naryPanmagic_local`, `naryPanmagic_global`, `naryPanmagic_five`, `naryPanmagic_thirteen_witness`). |

## Source Notes & Discrepancies

Five statement discrepancies in the compiled source text (`arXiv:2606.22221`)—concerning the Section 2 main anti-diagonal constant remark, the Section 4 commutation exponents at `n = 7`, the Section 6.2 conjugacy shift sign, the hypotheses of Lemma 1 for composite/characteristic-`2` moduli, and the Section 7 remark calling `π_3 D_7` ternary—together with the `3 ≤ n` restriction for `|D_n| = 2n` in Section 3, are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Verification

Build the paper umbrella and audit axioms from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2606_22221
```
