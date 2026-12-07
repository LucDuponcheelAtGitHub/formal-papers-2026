# An Elementary Method for Solving $Ax^4 - By^2 = 1$ (`arXiv:2603.05809v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *On an elementary method for solving $Ax^4-By^2=1$.*
- **Author**: P. G. Walsh
- **Source**: `arXiv:2603.05809v1` (2026-03-06 e-print; *Funct. Approx. Comment. Math.* Advance Publication 1–8 (2026), DOI `10.7169/facm/251013-23-12`)
- **Root module**: [`Papers.arxiv_2603_05809`](Papers/arxiv_2603_05809/)

## Overview & Scope

This formalization covers every mathematical definition, sequence identity, congruence, Jacobi-symbol argument, Bumby's theorem on $3 x^4 - 2 y^2 = 1$, and all Section 3 polynomial divisibilities, Conjecture 3.1, conditional consequences, and table counterexamples from `arXiv:2603.05809v1`. All declarations live in `namespace Papers.arxiv_2603_05809`. Section 1 and Section 3.1 also mention prior literature (Cohn's reduction and Akhtari's bound) and an empirical factor-base computation for $t \le 1000$ as narrative background context. See `## Formalization Notes` below for two parity hypotheses made explicit in the formalization (`Odd n` in Proposition 2.1 and `Odd i` in the Section 3 table for $d = 2, 6$).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Walsh's Conjecture 3.1 (`Papers.arxiv_2603_05809.WalshConjecture31At`, `Papers.arxiv_2603_05809.WalshConjecture31`) is defined as an explicit `Prop` predicate and passed only as an explicit hypothesis to the conditional Section 3 corollaries (`not_isSquare_seqP_one_mod_840_of_conj31`, `not_isSquare_seqP_neg_one_mod_840_of_conj31`, `quartic_eq_one_sol_of_conj31_of_modEq_pm_one`).

## Section-to-Module Mapping

All declarations below are inside `namespace Papers.arxiv_2603_05809`.

| Source Section / Location | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2, 2.2, 2.3, 3 (`lines 178–184`, `206–215`, `229`, `235`, `244`, `257–260`) | [`Sequence.lean`](Papers/arxiv_2603_05809/Sequence.lean) | `pellUnit`, `pellUnitZPow`, `seqP`, `seqQ`, `seq_pell_even`, `seq_pell_odd`, `seq_real_even`, `seq_real_odd`, `seqP_add_two_mul_modEq`, `seqQ_two_six_mul_eq`, `two_mul_seqP_add_one_dvd_seqQ_six`, `pell_eq_one_pos_iff_exists_seq`, `bumby_quad_pos_iff_exists_seq`, `bumby_quartic_pos_iff_exists_seq` |
| Section 2.1 (`lines 186–200`) | [`FactorBase.lean`](Papers/arxiv_2603_05809/FactorBase.lean) | `factorBase`, `prime_of_mem_factorBase`, `seqP_add_1680_zmod_eq`, `exists_jacobiSym_factorBase_eq_neg_one_of_odd`, `modEq_840_of_odd_of_seqP_eq_sq`, `even_index_zero_isSquare`, `even_index_four_isSquare` |
| Section 2.2 (`lines 217–238`) | [`MainCase.lean`](Papers/arxiv_2603_05809/MainCase.lean) | `threeOrd`, `paramD`, `paramA`, `paramB`, `paramA_mul_paramB`, `paramA_emod_twentyFour`, `three_dvd_paramB`, `paramB_emod_four`, `seqP_one_add_840_mul_modEq_eight_mul_sub_one`, `seqP_eight_mul_sub_one_modEq`, `seqP_one_add_840_mul_modEq`, `jacobiSym_seqP_one_add_840_mul`, `not_isSquare_seqP_one_mod_840` |
| Section 2.3 & Section 1 (`lines 165`, `242–246`) | [`BumbyTheorem.lean`](Papers/arxiv_2603_05809/BumbyTheorem.lean) | `gcd_seqP_two_three_factor_dvd_three`, `not_isSquare_seqP_three_mod_840`, `not_isSquare_seqP_neg_one_mod_840`, `not_isSquare_seqP_neg_three_mod_840`, `seqP_two_eq_sq_iff_of_odd`, `three_mul_pow_four_sub_two_mul_sq_eq_one_iff` |
| Section 3 (`lines 269–303`) | [`Extent.lean`](Papers/arxiv_2603_05809/Extent.lean) | `extentPoly`, `extentPoly_eval_seqP_mul`, `tablePoly2Pos_dvd_extentPoly`–`tablePoly6Neg_dvd_extentPoly`, `even_i_d2_jacobi_eq_one`, `even_i_d6_jacobi_eq_one`, `WalshConjecture31At`, `WalshConjecture31`, `walshConjecture31At_one`, `not_isSquare_seqP_one_mod_840_of_conj31`, `not_isSquare_seqP_neg_one_mod_840_of_conj31`, `quartic_eq_one_sol_of_conj31_of_modEq_pm_one`, `quartic_eq_one_sol_of_conj31_nonvacuous` |

## Formalization Notes

1. **Explicit odd-index hypothesis in Section 2.1 and Proposition 2.1** (`bumbyness.tex:191–193` and Proposition `prop` at `bumbyness.tex:198–200`, `arXiv:2603.05809v1`): While `bumbyness.tex:184` restricts the reduction of $3 x^4 - 2 y^2 = 1$ to odd indices $n$, the residue-class claim (`lines 191–193`) and the statement of Proposition 2.1 (`lines 198–200`, *"If $P_n = x^2$ for some integer $x$, then $n \equiv \pm 1, \pm 3 \pmod{840}$"*) do not repeat the parity condition. Because $P_k(2)$ is defined for all integers $k$ (`lines 178–180`), the even indices $n = 0$ and $n = 4$ satisfy $P_0(2) = 1 = 1^2$ and $P_4(2) = 49 = 7^2$ with $0, 4 \not\equiv \pm 1, \pm 3 \pmod{840}$ and have no $-1$ Legendre-symbol witness in the 27-prime factor base. Both counterexamples are proved in [`FactorBase.lean`](Papers/arxiv_2603_05809/FactorBase.lean) (`Papers.arxiv_2603_05809.even_index_zero_isSquare`, `Papers.arxiv_2603_05809.even_index_four_isSquare`, `Papers.arxiv_2603_05809.even_index_zero_no_factorBase_witness`, `Papers.arxiv_2603_05809.even_index_four_no_factorBase_witness`), and the repaired statements (`Papers.arxiv_2603_05809.exists_jacobiSym_factorBase_eq_neg_one_of_odd`, `Papers.arxiv_2603_05809.modEq_840_of_odd_of_seqP_eq_sq`) include the explicit `Odd k` / `Odd n` hypothesis and feed directly into all downstream proofs in [`BumbyTheorem.lean`](Papers/arxiv_2603_05809/BumbyTheorem.lean).
2. **Parity condition for $d = 2$ and $d = 6$ in the Section 3 table** (`bumbyness.tex:275–290`, `arXiv:2603.05809v1`): While the algebraic polynomial divisibilities $p(x) \mid P(x)$ for $t = d i^2 - 1$ hold unconditionally for all $i \in \mathbb{Z}$ (`Papers.arxiv_2603_05809.tablePoly2Pos_dvd_extentPoly`–`Papers.arxiv_2603_05809.tablePoly6Neg_dvd_extentPoly` in [`Extent.lean`](Papers/arxiv_2603_05809/Extent.lean)), the prose claim (`lines 277–290`) that the tabulated polynomials yield Jacobi symbol $-1$ without fail omits the restriction that $i$ be odd (explicitly stated only in Conjecture 3.1 at `line 298`). For even $i = 2$ at $n = 841 = 1 + 840 \cdot 1$ ($b = \mathrm{paramB}(1) = 21$), both sign choices in the $d = 2$ ($t = 7$) and $d = 6$ ($t = 23$) rows yield Jacobi symbol $+1$ rather than $-1$, as proved in `Papers.arxiv_2603_05809.even_i_d2_jacobi_eq_one` and `Papers.arxiv_2603_05809.even_i_d6_jacobi_eq_one`.

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```

## Source & Attribution

- **Title**: *On an elementary method for solving $Ax^4-By^2=1$.*
- **Author**: P. G. Walsh
- **Source**: <https://arxiv.org/abs/2603.05809> (`arXiv:2603.05809v1`, e-print dated 2026-03-06; *Funct. Approx. Comment. Math.* Advance Publication 1–8 (2026), DOI: `10.7169/facm/251013-23-12`)
- **Copyright**: Copyright © 2026 P. G. Walsh, retained under the source license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The underlying preprint and formalization are provided "as-is" without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2603_05809/` and `Papers/arxiv_2603_05809.lean`, together with `README.md`, are an AI-generated formalization adapted from `arXiv:2603.05809v1` by translating mathematical definitions, statements, and proofs into Lean 4 and documenting two explicit parity conditions under `## Formalization Notes`.
- **No Endorsement**: No endorsement by the original author (P. G. Walsh), publisher, or arXiv is implied.
