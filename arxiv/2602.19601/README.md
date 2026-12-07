# Formalization of *A family of maximal subalgebras of the Lie algebra $W_n(K)$* (`arXiv:2602.19601v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a formalization of the paper *A family of maximal subalgebras of the Lie algebra $W_n(K)$* (`arXiv:2602.19601v1`) by Y. Chapovskyi and A. Petravchuk, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external or custom axioms (see `## Formalization Notes` for the Case-1 statement repair of Theorem 2(1) and proof-calculation notes).

## Formalization Notes

The notes below record statement discrepancies and proof-calculation notes encountered while formalizing Y. Chapovskyi and A. Petravchuk, *"A family of maximal subalgebras of the Lie algebra~$W_n(K)$"* (`arXiv:2602.19601v1`, `__hap_Petr_26.tex`). See [README.md](README.md) for source attribution and license information.

---

### 1. Statement Discrepancy in Theorem 2(1)

- **Source location**: `__hap_Petr_26.tex`, lines 366–370 (`arXiv:2602.19601v1`, Section 3, Theorem 2, item 1).
- **Source statement**:
  > *"if $M$ is not a polynomial subalgebra and contains a nonzero ideal of rank $\le n - 1$, then $M$ has a unique maximal (by inclusion) polynomial ideal $M_0$ with $\mathrm{rk}(M_0) = k$ for some $k < n$ such that $M / M_0$ does not contain any ideals of rank $< n - k$."*
- **Note**: The theorem statement omits the word **"nonzero"** before *"ideals of rank $< n - k$"*. Because $k < n$ implies $n - k \ge 1$, the zero ideal $\bot$ of the quotient Lie algebra $M / M_0$ always has rank $0 < n - k$. Notice that the authors' own proof in `__hap_Petr_26.tex` (lines 394–399) explicitly includes the intended qualifier:
  > *"Finally, let $J / M_0$ be a nonzero ideal of the Lie algebra $M / M_0$ with $\mathrm{rk}\, J / M_0 < n - k$. ... Therefore, the factor-algebra $M / M_0$ has no nonzero ideals of rank $< n - k$."*
- **Formalized statement**: `Papers.arxiv_2602_19601.maximal_nonpoly_unique_max_poly_ideal` (and the non-polynomial branch of `Papers.arxiv_2602_19601.maximal_rank_eq_poly_or_nonpoly`) in `PolynomialSubalgebras.lean` includes the non-triviality condition `Q ≠ ⊥` on ideals `Q : LieIdeal K (M ⧸ M₀)`.
- **Counterexample**: `Papers.arxiv_2602_19601.errata_th_poly_part1_zero_ideal_counterexample` in `PolynomialSubalgebras.lean` verifies over any field $K$ of characteristic zero (in particular any algebraically closed field $K$ of characteristic zero, matching the source's standing assumption) that $M = m_1(K) \le W_2(K)$ satisfies all hypotheses of Theorem 2(1), while $Q = \bot \trianglelefteq M / M_0$ has quotient rank $0 < 2 - \mathrm{rk}(M_0)$.

---

### 2. Proof-Calculation Note in Theorem 1(1)

- **Source location**: `__hap_Petr_26.tex`, lines 218–231 (`arXiv:2602.19601v1`, Section 2, proof of Theorem 1, item 1).
- **Note**: The statement of Theorem 1(1) (`Papers.arxiv_2602_19601.maxSubalgebra_isCoatom` in `MaximalSubalgebras.lean`) holds without modification. In two intermediate bracket lines on p. 4 of the proof:
  1. At lines 218–220, for a linear homogeneous derivation $D_1 = \sum_{i, m} a_{i, m} x_m \partial_{x_i}$, the commutator $[x_{i_0} \partial_{x_{i_0}}, D_1]$ has $\partial_{x_{i_0}}$-coefficient $-\sum_{m \ne i_0} a_{i_0, m} x_m$ rather than $c_{i_0} x_{i_0}$. Since $i_0 > s$, every $\partial_{x_i}$-term with $i > s$ already lies in $m_s(K) \subseteq S$, so subtracting the $i > s$ tail still produces $x_{i_0} \sum_{i=1}^s c_i \partial_{x_i} \in S$ with $c_{j_0} \ne 0$.
  2. At lines 226–229, the displayed commutator
     $$\left[ x_{j_0} \frac{\partial}{\partial x_{i_0}},\; x_{i_0} \sum_{i=1}^s c_i \frac{\partial}{\partial x_i} \right]$$
     evaluates to $x_{j_0} \sum_{i=1}^s c_i \partial_{x_i} - c_{j_0} x_{i_0} \partial_{x_{i_0}}$ (whose second term has $\partial_{x_{i_0}}$, not $\partial_{x_{j_0}}$), as verified in `Papers.arxiv_2602_19601.errata_th_1_part1_bracket_counterexample` (`PolynomialSubalgebras.lean`) for $n = 2, s = 1$. Bracketing $x_{i_0} \sum_{i=1}^s c_i \partial_{x_i}$ instead with $x_{j_0} \partial_{x_{j_0}} \in m_s(K)$ directly yields $-c_{j_0} x_{i_0} \partial_{x_{j_0}} \in S$, completing the proof of Theorem 1(1) as intended.

## Source & Attribution

- **Title**: *A family of maximal subalgebras of the Lie algebra~$W_n(K)$*
- **Author(s)**: Y. Chapovskyi (Yevhenii Chapovskyi), A. Petravchuk
- **Copyright**: Copyright © 2026 Y. Chapovskyi, A. Petravchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19601 (`arXiv:2602.19601v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Generality

All definitions, lemmas, theorems, and remarks in `arXiv:2602.19601v1` are formalized on canonical Mathlib algebraic carriers inside `namespace Papers.arxiv_2602_19601`:

- **Polynomial ring and function field**: $P_n = K[x_1, \dots, x_n]$ (`MvPolynomial (Fin n) K`, abbreviated `Poly K n`) and $R_n = K(x_1, \dots, x_n)$ (`FractionRing (Poly K n)`, abbreviated `RatFunc K n`).
- **Witt Lie algebra**: $W_n(K) = \mathrm{Der}_K(P_n)$ (`Derivation K (Poly K n) (Poly K n)`, abbreviated `Witt K n`), equipped with its canonical free $P_n$-module basis $\{\partial_{x_1}, \dots, \partial_{x_n}\}$ (`wittBasis K n`).
- **Base-field generality**: Although the source paper assumes throughout that $K$ is an algebraically closed field of characteristic zero, every main theorem in this formalization holds over an **arbitrary field $K$ of characteristic zero** (`[Field K] [CharZero K]`), and algebraic constructions/identities that require even less structure are stated over `[CommRing K]` or `[CommRing K] [IsDomain K]`.
- **Cited external prerequisites proved from first principles**: Both external results used in the proof of Theorem 1 (`th_1` (3)–(4)) — the Makedonskyi–Petravchuk bound $\mathrm{dl}(L) \le 2 \dim_F(F \cdot L)$ for solvable Lie algebras of derivations of characteristic-zero fields and Martello's solvable subalgebra $s_n(K) \le W_n(K)$ of exact derived length $2 n$, together with the simplicity of $W_n(K)$ ($n \ge 1$) — are proved in full under standard Lean axioms.

## Module Structure & Result Mapping

| Module | Contents & Source Correspondence (`arXiv:2602.19601v1`) |
|:--- |:--- |
| `WittAlgebra.lean` | `Poly`, `Witt`, `wittBasis`, `eulerDerivation`, standard $\mathbb{Z}$-grading `wittHomogeneousSubmodule` / `IsGradedSubalgebra`; Lemma 1 (`lm:elem`: `bracket_smul_smul`, `bracket_smul_smul_of_comm`, `eulerDerivation_apply_of_isHomogeneous`, `bracket_eulerDerivation_of_mem_homogeneous`); Lemma 2 (`lm:grading`: `isGradedSubalgebra_of_eulerDerivation_mem`); simplicity of $W_n(K)$ (`isSimple_witt`). |
| `WittRank.lean` | `RatFunc`, `IsPolynomialSubalgebra`, `IsPolynomialIdeal` (`isPolynomialIdeal_sSup`), $P_n$-module and subset rank `moduleRank` and `subsetRank` ($\dim_{R_n}(R_n \otimes_{P_n} M)$), flatness/exactness additivity (`moduleRank_add_quotient`, `subsetRank_quotient_eq`), Noetherianity (`witt_isNoetherian`, `fg_of_isPolynomialSubalgebra`), and rank-$n$ denominator-clearing (`exists_nonzero_smul_witt_le_of_moduleRank_eq`). |
| `SolvableBound.lean` | Makedonskyi–Petravchuk theorem (`derivedLength_le_two_mul_derRank`) for solvable subalgebras $L \le \mathrm{Der}_K(F)$ over characteristic-zero field extensions $F / K$, and localization specializations `derivedLength_le_two_mul_of_isSolvable_witt` ($\mathrm{dl}(L) \le 2 n$) and `derivedLength_le_two_mul_sub_of_vanish` ($\mathrm{dl}(L) \le 2(n - s)$). |
| `MartelloSubalgebra.lean` | Martello's triangular subalgebra $s_n(K)$ (`martelloSubalgebra`), exact derived series (`derivedSeries_two_mul_martelloSubalgebra`, `derivedSeries_two_mul_add_one_martelloSubalgebra`), `martelloSubalgebra_isSolvable`, `derivedLength_martelloSubalgebra` ($\mathrm{dl}(s_n(K)) = 2 n$), and tail ideals (`derivedLength_martelloTail`, $\mathrm{dl} = 2(n - s)$). |
| `MaximalSubalgebras.lean` | $m_s(K)$ (`maxSubalgebra`) and $I_s$ (`idealS`); Theorem 1 (`th_1`): (1) `maxSubalgebra_isCoatom`, (2) `isPolynomialIdeal_idealS`, `idealSEquivTensor`, `maxSubalgebraQuotEquivWitt`, (3) `idealS_unique_nontrivial`, (4) `isEmpty_lieEquiv_maxSubalgebra_of_ne` / `nonempty_lieEquiv_maxSubalgebra_iff`; Section 2 Remarks: `partitionMaxSubalgebra_isCoatom` ($m_I(K)$) and `twoStepSubalgebra_lt_maxSubalgebra` / `not_isCoatom_twoStepSubalgebra` ($m_{s_1, s_2}$). |
| `PolynomialSubalgebras.lean` | Product Lie subalgebra $I L$ (`idealMulLieSubalgebra`, `isPolynomialSubalgebra_idealMulLieSubalgebra`, `le_top_idealMulLieSubalgebra`, `subsetRank_idealMulLieSubalgebra`, `exists_fin_generators_of_isPolynomialSubalgebra`); Theorem 2 (`th:poly`): `maximal_nonpoly_unique_max_poly_ideal`, `exists_ideal_mul_witt_le_of_isPolynomialSubalgebra`, and `maximal_rank_eq_poly_or_nonpoly`; intended-domain non-vacuity witnesses (`maxSubalgebra_nonpoly_witness`, `firstVarVanishSubalgebra_contains_idealMul_witt`) and counterexamples for `## Formalization Notes`. |

See `## Formalization Notes` for statement discrepancies and proof notes observed during formalization.
