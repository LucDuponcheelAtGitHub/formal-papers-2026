# Formalization of *Calculating the floor of $y^{1/m}$* (`arXiv:2607.03462`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandros V. Gerbessiotis, *Calculating the floor of $y^{1/m}$*
(`arXiv:2607.03462`), covering all compiled definitions, intermediate lemmas, integer
Newton-Raphson algorithms (`FindFloor` and `FindFloor2`), candidate-solution verification
(`CheckCandidateSolution`), perfect-power identification criteria, and worked numerical examples.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX
source (`ag26arxv2a.tex`, lines 31–1260) of Alexandros V.
Gerbessiotis, *Calculating the floor of $y^{1/m}$* (`arXiv:2607.03462`), together with
machine-checked counterexamples and amended statements in `Papers/arxiv-2607.03462/`.

### 1. Lower-Bound and Equality Claims in Lemmas 8, 9, and Case 2 (Section 3)

- **Source location**: `ag26arxv2a.tex` (`arXiv:2607.03462`),
  Section 3(d), Lemma 8 (lines 964–972), Lemma 9 (lines 1013–1023),
  and Case 2 (lines 1062–1066).
- **Note**:
  Both Lemma 8 (line 968) and Lemma 9 (line 1017) state that if
  $x_0 \ge y^{1/m} \ge \lfloor y^{1/m} \rfloor$, then $x_i \ge y^{1/m}$ for every $i \ge 0$
  (justified in the text by citing Lemma 7, which establishes only
  $x_i \ge \lfloor y^{1/m} \rfloor$). Lemma 9 (lines 1018–1022) and Case 2
  (line 1066) further conclude from $x_i \le y^{1/m}$ and $x_i \ge \lfloor y^{1/m} \rfloor$
  that $x_i = \lfloor y^{1/m} \rfloor = y^{1/m}$. Whenever $y$ is not an $m$-th power and the
  sequence reaches $x_i = \lfloor y^{1/m} \rfloor$, we have $x_i < y^{1/m}$ and
  $\lfloor y^{1/m} \rfloor \ne y^{1/m}$.
- **Machine-checked counterexamples (on genuine carriers satisfying $y > 2$ and $m > 1$)**:
  - `erratum_lemn2_counterexample_small` and `erratum_lemn3_counterexample_small`
    (`Papers/arxiv-2607.03462/ErrataCounterexamples.lean`): for $y = 3 > 2$ and $m = 2 > 1$,
    the initial guess $x_0 = \mathrm{init2}(3, 2) = 2$ satisfies $3^{1/2} \le x_0$, yet at
    $i = 1$ the iterate is $x_1 = 1 < 3^{1/2}$ (so $x_1 \ge y^{1/m}$ fails), and $x_1 \le 3^{1/2}$
    holds while $\lfloor 3^{1/2} \rfloor = 1 \ne 3^{1/2}$.
  - `example8_seq2_six_lt_rpow` (`Papers/arxiv-2607.03462/SecondApproach.lean`) and
    `erratum_lemn2_counterexample_example8` (`Papers/arxiv-2607.03462/ErrataCounterexamples.lean`):
    in the paper's own Example 8 ($y = 52523350141 > 2$, $m = 7 > 1$), the iterate at $i = 6$ is
    $x_6 = 33 < 52523350141^{1/7}$ with $\lfloor 52523350141^{1/7} \rfloor \ne 52523350141^{1/7}$.
- **Formalized statement**:
  Replacing $x_i \ge y^{1/m}$ with $x_i \ge \lfloor y^{1/m} \rfloor$ (`seq2_ge_floor_rpow`) and
  concluding $x_i = \lfloor y^{1/m} \rfloor$ whenever $x_i \le y^{1/m}$
  (`seq2_eq_floor_of_le_rpow`, `erratum_lemn2_lemn3_repaired`, with $x_i = y^{1/m}$ iff
  $x_i^m = y$ by `seq2_eq_rpow_iff_pow_eq`) yields true statements that suffice for Case 2
  (`seq2_eq_floor_of_le_succ`) and the full correctness proof of Algorithm 2 (`FindFloor2`)
  (`findFloor2_correct`).

### 2. Candidate-Selection Return Value in Algorithm 1 (`FindFloor`, Section 2)

- **Source location**: `ag26arxv2a.tex` (`arXiv:2607.03462`),
  Section 2, Algorithm 1 (`FindFloor`, lines 638–640 and 646–648; also `\KwOut` on
  line 621).
- **Note**:
  In both Case 1 ($x_{i+1} = x_i$) and Case 2 ($x_{i-1} > x_i$ and $x_i < x_{i+1}$), the
  second conditional branch tests `CheckCandidateSolution(x_i + 1, y, m) = YES` and then
  returns $x_i$ instead of $x_i + 1$ (and line 621 writes `\KwOut` as
  $\lfloor x^{1/m} \rfloor = y$ instead of $x = \lfloor y^{1/m} \rfloor$).
- **Machine-checked counterexample**:
  - `erratum_alg1_candidate_counterexample` (`Papers/arxiv-2607.03462/ErrataCounterexamples.lean`):
    on the standalone candidate-selection conditional `alg1CandidateCheckLiteral` with
    $x_i = 2 > 1$, $y = 27 > 2$, and $m = 3 > 1$ (satisfying both the standing assumptions and
    Algorithm 3's (`CheckCandidateSolution`) `\KwIn` precondition $x, y, m > 1$, with
    $\lfloor 27^{1/3} \rfloor = 3 \in \{x_i, x_i + 1\}$), `CheckCandidateSolution(2, 27, 3)` is
    `false` and `CheckCandidateSolution(3, 27, 3)` is `true`, so the literal branch returns `2`
    whereas $\lfloor 27^{1/3} \rfloor = 3$.
- **Formalized statement**:
  Returning $x_i + 1$ when `CheckCandidateSolution(x_i + 1, y, m) = YES`
  (`alg1CandidateCheckRepaired_correct`) recovers $\lfloor y^{1/m} \rfloor$ whenever
  $\lfloor y^{1/m} \rfloor \in \{x_i, x_i + 1\}$. Moreover, along any execution starting from
  $x_0 = \mathrm{init1}(y, m)$ with $y > 2$ and $m > 1$, the invariant
  $x_i \ge \lfloor y^{1/m} \rfloor$ (`seq1_ge_floor_rpow`) guarantees that the first check
  `CheckCandidateSolution(x_i, y, m) = YES` always succeeds first, so both the repaired
  algorithm (`findFloor1_correct`) and the literal pseudocode (`findFloor1Literal_correct`,
  `findFloor1Literal_eq_findFloor1`) return $\lfloor y^{1/m} \rfloor$.

### 3. Additional Typographical Notes in the Compiled Source

- **Examples 3 and 4 (`ag26arxv2a.tex` lines 680–690) and Section 4 remark (lines 1201–1206)**:
  For $y = 52523350144$ and $y = 52523350141$ with $m = 7$, Eq. (6) gives
  $x_0 = 2^{1 + \lfloor \lceil \lg y \rceil / 7 \rfloor} = 2^{1 + \lfloor 36 / 7 \rfloor} = 64$,
  producing the sequences `64, 54, 46, 40, 36, 34, 34` (output `34`) and
  `64, 54, 46, 40, 36, 34, 33, 34` (output `33`), formalized in `example3_seq1_and_findFloor1`
  and `example4_seq1_and_findFloor1`. The source text displays sequences starting from $32$,
  which lies strictly below $y^{1/7}$ ($32^7 = 2^{35} < 52523350141$) and violates
  Eqs. (8)–(9); indeed $x_0 = 64$ is the unique power of $2$ satisfying
  Eq. (9), so under valid initialization `FindFloor` and `FindFloor2` generate
  identical traces on Examples 3/7 and 4/8 (`seq2_eq_seq1_of_init_eq`, `init2_le_init1`).
- **Second derivative exponent (`ag26arxv2a.tex` line 851)**: Section 3(c) prints
  $f''(x) = y m (1 - 1/m) x^{-m+1}$, whereas lines 856–858 evaluate the true second derivative
  $y m (1 - 1/m) x^{-m-1}$ at $x = y^{1/m}$ (`hasDerivAt_nrStep2Deriv`,
  `nrStep2SecondDeriv_at_rpow_inv`).
- **Intermediate inequality in Eq. (33) (`ag26arxv2a.tex` line 1086)**: The middle
  step of the equivalence chain between $((m - 1) x_i + y / x_i^{m-1}) / m \ge x_i$ and
  $x_i \le y^{1/m}$ is printed as $x_i^m \le y^{1/m}$ instead of $x_i^m \le y$
  (`nrStep2Real_ge_iff_pow_le`).
- **Output specification typo in Algorithm 2 (`FindFloor2`, `ag26arxv2a.tex` line 1114)**: As in
  Algorithm 1 (`FindFloor`, line 621), `\KwOut` prints $\lfloor x^{1/m} \rfloor = y$ instead of
  $x = \lfloor y^{1/m} \rfloor$.

## Source & Attribution

- **Title**: *Calculating the floor of $y^{1/m}$*
- **Author(s)**: Alexandros V. Gerbessiotis
- **Copyright**: Copyright © 2026 Alexandros V. Gerbessiotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03462 (`arXiv:2607.03462v1`); arXiv `math.NT` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Formalizes the compiled LaTeX source (`ag26arxv2a.tex`, lines 31–1260 up to `\end{document}`), excluding uncompiled post-`\end{document}` notes and commented lines.
- **Standing domain assumptions & formalization notes**: Both integer Newton-Raphson algorithms operate on natural numbers $y > 2$ and $m > 1$ (as stated in the Abstract and Algorithm `F2`'s `\KwIn` specification; Section 3's results in `SecondApproach.lean` hold more generally for all $y > 0$ and $m > 1$). Two intermediate statement discrepancies in the source preprint are documented with machine-checked counterexamples and amended statements in `## Formalization Notes`.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2607_03462` and are re-exported by `Papers/arxiv-2607.03462.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.03462/FloorAndPowerBasics.lean` | Section 1, Section 2 (`pp1a`, `pp1b`, `eqFloor`), Section 3 (`nnp1`, Algorithm `CF`) | `IsPerfectPower`, `le_logb_two_of_pow_eq`, `le_nat_log_two_of_pow_eq`, `exists_pow_eq_iff_floor_rpow_pow`, `isPerfectPower_iff_exists_prime_le_nat_log_two`, `sub_one_lt_floor_le_self_le_ceil_lt_add_one`, `ceil_le_one_add_floor`, `floor_floor_add_intCast_div_natCast`, `checkCandidateSolution`, `floor_rpow_inv_eq_nthRoot`, `nat_log_two_eq_floor_logb`, `ceilLog2Nat_eq_nat_clog`, `ceilLog2Nat_eq_ceil_logb` |
| `Papers/arxiv-2607.03462/FirstApproach.lean` | Section 2 (Algorithm `F1` `FindFloor`, Eqs. `pp2`–`pp10a`, Lemmas `ppl1`–`ppl2a`, Lemma 1, Examples 1–4) | `nrFun1`, `hasDerivAt_nrFun1`, `nrStep1Real`, `nrStep1Int`, `nrStep1Int_eq_ediv`, `nrStep1Nat`, `init1`, `rpow_inv_le_init1`, `init1_le_four_mul_rpow_inv`, `init1_logb_bounds_iff`, `seq1`, `seq1_ge_floor_rpow`, `seq1_succ_ge_rpow_sub_one`, `seq1_succ_le_of_ge_rpow`, `exists_pow_eq_iff_candidate_pow_eq`, `findFloor1`, `findFloor1Literal`, `findFloor1_correct`, `findFloor1_eq_nthRoot`, `example1_seq1_and_findFloor1`–`example4_seq1_and_findFloor1` |
| `Papers/arxiv-2607.03462/SecondApproach.lean` | Section 3 (Algorithm `F2` `FindFloor2`, Eqs. `npp3`–`npp7`, Lemmas `lemn1`–`lemn3`, Lemma 2, Examples 5–8) | `nrStep2Real`, `nrStep2Nat`, `nrStep2Nat_eq_floor_floor`, `nrStep2Nat_eq_floor_real`, `init2`, `rpow_inv_le_init2`, `nrStep2Deriv`, `nrStep2SecondDeriv`, `hasDerivAt_nrStep2Real`, `hasDerivAt_nrStep2Deriv`, `rpow_inv_le_nrStep2Real`, `seq2`, `seq2_ge_floor_rpow`, `seq2_succ_lt_of_gt_rpow`, `seq2_eq_floor_of_le_rpow`, `findFloor2`, `findFloor2_correct`, `findFloor2_eq_nthRoot`, `example5_seq2_and_findFloor2`–`example8_seq2_and_findFloor2` |
| `Papers/arxiv-2607.03462/ErrataCounterexamples.lean` | Section 4 comparison & `## Formalization Notes` counterexamples | `nrStep2Nat_eq_nrStep1Nat`, `init2_le_init1`, `findFloor1_eq_findFloor2`, `erratum_lemn2_counterexample_small`, `erratum_lemn3_counterexample_small`, `erratum_lemn2_counterexample_example8`, `erratum_lemn2_lemn3_repaired`, `erratum_alg1_candidate_counterexample`, `alg1CandidateCheckRepaired_correct` |
