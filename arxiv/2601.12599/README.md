# Elementary Proofs of Ring Commutativity Theorems (`arXiv:2601.12599v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every theorem, lemma, corollary, and alternative proof in Michael Kinyon
and Desmond MacHale, *Elementary Proofs of Ring Commutativity Theorems* (`arXiv:2601.12599v1`,
published in *Irish Mathematical Society Bulletin*, 96, Winter 2025/26, pp. 53–62), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s over
arbitrary associative non-unital rings (`NonUnitalRing`). All paper declarations live strictly
inside `namespace Papers.arxiv_2601_12599`.

## Formalization Notes

### Remark on Proof Details

Every theorem, lemma, and corollary statement in `commutativity_theorems_bims.tex`
is mathematically sound as stated and is formalized verbatim over arbitrary associative non-unital
rings (`NonUnitalRing R`).

For completeness, one proof-internal detail in Lemma `Lem:NL` (line 439) is worth noting: the
proof in the paper writes $\mathrm{ad}(p(x)) = p(\mathrm{ad}(x))$ for $p(t) = q(t^2) t^2 \in
\mathbb{Z}[t]$ citing Lemma `Lem:ad_squares`, although Lemma `Lem:ad_squares` establishes
$\mathrm{ad}(x^{2^n}) = \mathrm{ad}(x)^{2^n}$ only for powers of $2$ (not for arbitrary even
exponents such as $6$). The statement of Lemma `Lem:NL` itself is completely true without
modification: from $\mathrm{ad}(x)^2(y) = 0$ and Lemma `Lem:ad_squares` for $n = 1$, we obtain
$[x^2, y] = \mathrm{ad}(x^2)(y) = \mathrm{ad}(x)^2(y) = 0$, so $x^2$ commutes with $y$; hence
every power $(x^2)^k = x^{2k}$ ($k \ge 1$) commutes with $y$, giving $[p(x), y] = 0$ and therefore
$[x, y] = 0$ directly.

## Source & Attribution

- **Title**: Elementary Proofs of Ring Commutativity Theorems
- **Authors**: Michael Kinyon and Desmond MacHale
- **Copyright**: Copyright © 2026 Michael Kinyon and Desmond MacHale (retained by the authors under
  the source license).
- **Source**: [https://arxiv.org/abs/2601.12599](https://arxiv.org/abs/2601.12599)
  (`arXiv:2601.12599v1`; *Irish Mathematical Society Bulletin*, 96, Winter 2025/26, pp. 53–62,
  DOI `10.33232/BIMS.0096.53.62`, source file `commutativity_theorems_bims.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed without warranties; see Section 5 of
  the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_12599/`,
  `Papers/arxiv_2601_12599.lean`, and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint. Mathematical statements and proofs have been
  translated and formally verified in Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Generality

- **Generality**: Following the paper's convention (§1), all rings are associative and not assumed
  to have a multiplicative identity (`NonUnitalRing R`), using positive semigroup powers
  `Semigroup.ppow` ($x^n$ for $n \in \mathbb{N}_+$) and Mathlib's non-unital center
  `NonUnitalSubring.center R`.
- **Coverage**: All lemmas, theorems, corollaries, and alternative proofs from Sections 2 and 3
  are formalized faithfully inside `namespace Papers.arxiv_2601_12599`. Jacobson's general
  theorem and Herstein's general theorem (where $n = n(x)$ depends on $x$) are cited in Section 1
  only as background context; the paper's results are the fixed-exponent theorems in Sections 2
  and 3.

## Section-to-Module Map

| Source section | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §2 preliminaries (reduced, reversible, potent, $n$-potent, Buckley, Freshman's dream) | `PaperLib.RingTheory.Commutativity.Basic` | `Ring.IsNonUnitalReduced`, `Ring.IsPotent`, `Ring.IsNPotent`, `IsIdempotentElem.mem_center_of_isReversible`, `Ring.mem_center_of_sq_eq_zsmul`, `Ring.ppow_mem_center_of_isNPotent_two_mul_add_one`, `Ring.zsmul_sq_mem_center_of_anticommutator_mem_center`, `Ring.mul_comm_of_sq_add_self_mem_center`, `Nat.even_choose_two_pow`, `Ring.add_ppow_two_pow_of_two_nsmul_eq_zero` |
| §2 (`Eqn:reduced`–`Thm:x5=x`: preliminaries & $n = 2, 3, 4, 5$) | `Papers.arxiv_2601_12599.Section2` | `isNonUnitalReduced_iff_no_nilpotent`, `isNonUnitalReduced_of_isPotent`, `isReversible_of_isNonUnitalReduced`, `isReversible_of_isNPotent_direct`, `idempotent_mem_center_of_isNonUnitalReduced`, `idempotent_mem_center_of_isReversible`, `mem_center_of_sq_eq_zsmul`, `ppow_pred_central_idempotent`, `buckley_ppow_mem_center`, `two_nsmul_eq_zero_of_even_isNPotent`, `mul_comm_of_isNPotent_two` (plus classic & Brandenburg alternative proofs), `mul_comm_of_isNPotent_three` (plus alternative proof), `mul_comm_of_isNPotent_four`, `mul_comm_of_isNPotent_five` |
| §2 (`Thm:x7=x`–`Cor:x6or10=x`: $n = 7$, $2^i + 2^j$, $2^i + 2$, and witnesses) | `Papers.arxiv_2601_12599.Section2Families` | `mul_comm_of_isNPotent_seven`, `mul_comm_of_isNPotent_two_pow_add_two_pow`, `mul_comm_of_isNPotent_two_pow_add_two`, `witness_nonUnital_isNPotent_two` |
| §3 preliminaries (adjoint `ad`, zero-constant polynomial evaluation, condition `(E)`) | `PaperLib.RingTheory.Commutativity.Adjoint` | `Ring.ad`, `Ring.adHom`, `Ring.ad_lie`, `Ring.evalZeroConst`, `Ring.two_nsmul_ad_eq_zero_of_evenPolyCentral`, `Ring.ad_pow_two_pow_eq_ad_ppow`, `Ring.ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral`, `Ring.ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral`, `Ring.ad_sum_two_pow_eq_zero_of_ppow_sub_central` |
| §3 (`Lem:even`–`Thm:exp8`: Herstein $n = 2, 4, 8$ and witnesses) | `Papers.arxiv_2601_12599.Section3` | `two_nsmul_ad_eq_zero_of_evenPoly`, `two_nsmul_ad_eq_zero_iff_lie_comm`, `ad_pow_two_pow_eq`, `lie_eq_zero_of_lie_lie_eq_zero`, `lie_eq_zero_of_lie_lie_eq`, `lie_sum_two_pow_eq_zero`, `mul_comm_of_sq_sub_self_central`, `mul_comm_of_fourth_sub_self_central`, `mul_comm_of_eighth_sub_self_central`, `witness_herstein_not_npotent`, `witness_nonUnital_herstein` |
| Paper umbrella | `Papers.arxiv_2601_12599` | Re-exports `Section2`, `Section2Families`, and `Section3` |

## TeX-to-Lean Correspondence

| Paper label / item (`commutativity_theorems_bims.tex`) | Lean declaration |
|:--- |:--- |
| Equation `(1)` (, lines 131–135) | `Papers.arxiv_2601_12599.isNonUnitalReduced_iff_no_nilpotent`, `Papers.arxiv_2601_12599.isNonUnitalReduced_of_isPotent` |
| Equation `(2)` (, lines 138–141) | `Papers.arxiv_2601_12599.isReversible_of_isNonUnitalReduced` |
| Direct equational reversibility of $n$-potent rings (line 143) | `Papers.arxiv_2601_12599.isReversible_of_isNPotent_direct` |
| Idempotent centrality in reduced rings (line 145) | `Papers.arxiv_2601_12599.idempotent_mem_center_of_isNonUnitalReduced` |
| Lemma  (line 147) | `Papers.arxiv_2601_12599.idempotent_mem_center_of_isReversible` |
| Lemma  /  (line 157) | `Papers.arxiv_2601_12599.mem_center_of_sq_eq_zsmul` |
| Lemma  /  (line 175) | `Papers.arxiv_2601_12599.ppow_pred_central_idempotent` |
| Lemma  (line 186) | `Papers.arxiv_2601_12599.buckley_ppow_mem_center` |
| Lemma  (line 197) | `Papers.arxiv_2601_12599.two_nsmul_eq_zero_of_even_isNPotent` |
| Theorem  (line 207) & Alt. proofs 1–2 | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two`, `mul_comm_of_isNPotent_two_classic`, `brandenburg_commutator_identity`, `mul_comm_of_isNPotent_two_brandenburg` |
| Theorem  (line 232) & Alt. proof | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_three`, `mul_comm_of_isNPotent_three_alt` |
| Lemma  (line 249) | `Papers.arxiv_2601_12599.zsmul_sq_mem_center_of_anticommutator` |
| Lemma  (line 257) | `Papers.arxiv_2601_12599.mul_comm_of_sq_add_self_mem_center` |
| Lemma  (line 265) | `Papers.arxiv_2601_12599.even_choose_two_pow` |
| Theorem  (line 273) | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_four` |
| Theorem  (line 282) | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_five` |
| Theorem  (line 300) | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_seven` |
| Theorem  (line 334) | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_pow_add_two_pow` |
| Corollary  (line 358) | `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_pow_add_two` |
| Section 3 commutator & $\mathrm{ad}$ identities (lines 370–383) | `Ring.ad`, `Ring.adHom`, `Ring.ad_add`, `Ring.ad_lie`, `Ring.ad_skew`, `Ring.lie_self_ring` |
| Condition `(E)` (lines 386–389) | `Ring.evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x` |
| Lemma  (line 392) | `Papers.arxiv_2601_12599.two_nsmul_ad_eq_zero_of_evenPoly` |
| Section 3 remark on $[x, y] = [y, x]$ (line 400) | `Papers.arxiv_2601_12599.two_nsmul_ad_eq_zero_iff_lie_comm` |
| Lemma  (line 402) | `Papers.arxiv_2601_12599.ad_pow_two_pow_eq` |
| Lemma  (line 427) | `Papers.arxiv_2601_12599.lie_eq_zero_of_lie_lie_eq_zero` |
| Lemma  (line 442) | `Papers.arxiv_2601_12599.lie_eq_zero_of_lie_lie_eq` |
| Theorem  (line 461) | `Papers.arxiv_2601_12599.mul_comm_of_sq_sub_self_central` |
| Lemma  (line 471) | `Papers.arxiv_2601_12599.lie_sum_two_pow_eq_zero` |
| Theorem  (line 490) | `Papers.arxiv_2601_12599.mul_comm_of_fourth_sub_self_central` |
| Theorem  (line 500) | `Papers.arxiv_2601_12599.mul_comm_of_eighth_sub_self_central` |
