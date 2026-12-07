# Formalization of `arXiv:2604.04553v1` — *Strict Schur Multiplicity on Integer Intervals with Negative Left Endpoint*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the minimum number of monochromatic solutions to the strict Schur inequality in 2-colored integer intervals with negative left endpoint*
- **Authors**: Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang
- **Copyright**: Copyright © 2026 Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2604.04553 (`arXiv:2604.04553v1`, submitted 2026-04-06; `Multiplicity_for_integers__1_.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_04553.lean` and `Papers/arxiv_2604_04553/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2604_04553.lean` (`Papers.arxiv_2604_04553`)
- **Mathematical scope**: Complete, `sorry`-free formalization in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every definition, lemma, proposition, and theorem in `arXiv:2604.04553v1`, including complete proofs of the two cited positive-interval results of Kosek, Robertson, Sabo, and Schaal (2010), Theorems 1 and 7 (restated as Theorems 1.2 and 1.3 in Section 1).

## Mathematical Overview

For integers $a \le b$ and a $2$-coloring $\Delta : [a, b] \to \{0, 1\}$, let $s(\Delta; a, b)$ count monochromatic triples $(x_1, x_2, x_3) \in [a, b]^3$ satisfying the strict Schur inequality system
$$x_1 \le x_2 \le x_3 \quad \text{and} \quad x_1 + x_2 < x_3,$$
and let $M_k(n) = \min_{\Delta : [k + 1, k + n] \to \{0, 1\}} s(\Delta; k + 1, k + n)$ denote its Ramsey multiplicity on $[k + 1, k + n]$. Kosek, Robertson, Sabo, and Schaal (2010) resolved $k \ge 0$ and left open the range $k \le -2$, where $[k + 1, k + n] = [1 - t, n - t]$ ($t = -k \ge 2$) contains a fixed nonpositive block interacting with a positive tail.

1. **Core Definitions & Sign Decomposition (`Defs.lean`)**:
   - Defines `Papers.arxiv_2604_04553.Int.IsStrictSchurTriple`, uncolored counts `Papers.arxiv_2604_04553.Int.setStrictSchurCount` and `Papers.arxiv_2604_04553.Int.strictSchurCount` ($S(a, b)$), $2$-colorings on `↥(Finset.Icc a b) → Fin 2`, monochromatic counts `Papers.arxiv_2604_04553.Int.monoStrictSchurCount` ($s(\Delta; a, b)$), multiplicity `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity` ($M_k(n)$), complement colorings `Papers.arxiv_2604_04553.Int.complementColoring`, sign-block parameters `(negColorZeroCount, zeroColorParam, posColorZeroCount)`, the four-type partition `PPP` / `QQQ` / `QQP` / `QPP` (`Papers.arxiv_2604_04553.Int.monoStrictSchurCount_eq_add_four_types`), `Papers.arxiv_2604_04553.Int.twoBlockColoring`, `Papers.arxiv_2604_04553.Int.IsPosTwoBlockColoring`, the finite-reduction objective `Papers.arxiv_2604_04553.Int.reductionObjective` ($G_{t, N, a, \varepsilon}(q)$), and the asymptotic constant `Papers.arxiv_2604_04553.Int.strictSchurAsymptoticConst` ($C = \frac{1}{12(1 + 2\sqrt{2})^2}$).
2. **Positive-Interval Solution Counts & KRSS Multiplicity (`PositiveInterval.lean`)**:
   - Proves Proposition 2.1: both the binomial sum formula in Eq. (2.1) (`Papers.arxiv_2604_04553.Int.strictSchurCount_eq_sum`) and the three-branch closed form (`Papers.arxiv_2604_04553.Int.strictSchurCount_eq_zero_of_sub_two_mul_nonpos`, `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_of_sub_two_mul_even`, `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_of_sub_two_mul_odd`, `Papers.arxiv_2604_04553.Int.strictSchurCount_closedForm`).
   - Proves Theorem 1.2 (`Papers.arxiv_2604_04553.Int.kosek_robertson_sabo_schaal_lower_bound`) by four-case endpoint-peeling induction across shifted positive intervals, deduces the accompanying minimization formula for $M_k(n)$ (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nonneg_eq_min`), and proves Theorem 1.3 (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_asymptotic_nonneg` and `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isBigO_nonneg`) via exact algebraic square-completion on $x^3 + (1 - 2x)^3$.
3. **Purely Nonpositive Intervals (`Nonpositive.lean`)**:
   - Establishes exact pair and nondecreasing-triple counts on finite sets of integers (`Papers.arxiv_2604_04553.Int.card_filter_lt_pair`, `Papers.arxiv_2604_04553.Int.card_filter_le_pair`, `Papers.arxiv_2604_04553.Int.card_filter_nondecreasing_triple`, `Papers.arxiv_2604_04553.Int.setStrictSchurCount_of_forall_nonpos`), midpoint convexity of $\binom{m + 2}{3} + \binom{n - m + 2}{3}$, and Theorem 3.1 / Theorem 1.1(a) (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_of_lt`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_self`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nonpositive`).
4. **Exact Finite Reduction for Intervals Crossing Zero (`ExactReduction.lean`)**:
   - Proves Lemma 4.1 (`Papers.arxiv_2604_04553.Int.params_complementColoring`, `Papers.arxiv_2604_04553.Int.exists_minimizer_posColorZeroCount_le_half`), Lemmas 4.2–4.4 (`Papers.arxiv_2604_04553.Int.countQQQ_eq`, `Papers.arxiv_2604_04553.Int.countQQP_eq`, `Papers.arxiv_2604_04553.Int.countQPP_eq`), Theorem 4.5 (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_exact_reduction` and `Papers.arxiv_2604_04553.Int.exists_isPosTwoBlockColoring_eq_reductionObjective`), and the combined Theorem 1.1 (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_intro_exact`).
5. **Cubic Asymptotics for Fixed Negative Left Endpoint (`Asymptotics.lean`)**:
   - Proves the uniform $O_t(N^2)$ remainder estimate on non-`PPP` contributions in Eq. (5.1) (inside the proof of Theorem 5.1, Section 5: `Papers.arxiv_2604_04553.Int.exists_uniform_bound_reductionObjective_sub_pos`).
   - Proves Theorem 1.4 (Section 1), giving the quantitative $O_k(n^2)$ and shifted $O_t(N^2)$ cubic error bounds (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isBigO_neg` and `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_sub_shifted_cubic_isBigO`).
   - Proves Theorem 5.1 (Section 5), giving the multiplicative $(1 + o_k(1))$ cubic asymptotic formula and ratio limits (`Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_asymptotic_neg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isLittleO_neg`, and `Papers.arxiv_2604_04553.Int.tendsto_strictSchurMultiplicity_div_cubic_neg`), together with concrete specializations at $k = -2$ and $k = -3$.

## Source-to-Lean Correspondence

| Paper Item (`Multiplicity_for_integers__1_.tex`, `arXiv:2604.04553v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Notation ($s(\Delta; a, b)$, $M_k(n)$, $G_{t,N,a,\varepsilon}(q)$, $C$) | `Defs.lean` | `Papers.arxiv_2604_04553.Int.IsStrictSchurTriple`, `Papers.arxiv_2604_04553.Int.strictSchurCount`, `Papers.arxiv_2604_04553.Int.monoStrictSchurCount`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity`, `Papers.arxiv_2604_04553.Int.reductionObjective`, `Papers.arxiv_2604_04553.Int.strictSchurAsymptoticConst` |
| Sec. 1, Theorem 1.1 | `Nonpositive.lean`, `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nonpositive`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_exact_reduction`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_intro_exact` |
| Sec. 1, Theorem 1.2 (KRSS 2010, Theorem 1) & accompanying minimization formula | `PositiveInterval.lean` | `Papers.arxiv_2604_04553.Int.kosek_robertson_sabo_schaal_lower_bound`, `Papers.arxiv_2604_04553.Int.monoStrictSchurCount_twoBlockColoring`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nonneg_eq_min` |
| Sec. 1, Theorem 1.3 (KRSS 2010, Theorem 7) | `PositiveInterval.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isBigO_nonneg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isLittleO_nonneg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_asymptotic_nonneg`, `Papers.arxiv_2604_04553.Int.tendsto_strictSchurMultiplicity_div_cubic_nonneg` |
| Sec. 1, Theorem 1.4 (quantitative $O_k(n^2)$ / $O_t(N^2)$ cubic asymptotic) | `Asymptotics.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isBigO_neg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nat_sub_cubic_isBigO_neg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_sub_shifted_cubic_isBigO`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_add_sub_cubic_isBigO` |
| Sec. 2, Proposition 2.1 & Eq. (2.1) | `PositiveInterval.lean` | `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_sum`, `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_zero_of_sub_two_mul_nonpos`, `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_of_sub_two_mul_even`, `Papers.arxiv_2604_04553.Int.strictSchurCount_eq_of_sub_two_mul_odd`, `Papers.arxiv_2604_04553.Int.strictSchurCount_closedForm` |
| Sec. 3, Theorem 3.1 | `Nonpositive.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_of_lt`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_neg_self`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_nonpositive` |
| Sec. 4, Lemma 4.1 | `Defs.lean`, `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.monoStrictSchurCount_complementColoring`, `Papers.arxiv_2604_04553.Int.params_complementColoring`, `Papers.arxiv_2604_04553.Int.exists_minimizer_posColorZeroCount_le_half` |
| Sec. 4, Lemma 4.2 | `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.countQQQ_eq` |
| Sec. 4, Lemma 4.3 | `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.countQQP_eq` |
| Sec. 4, Lemma 4.4 | `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.countQPP_eq` |
| Sec. 4, Theorem 4.5 | `ExactReduction.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_exact_reduction`, `Papers.arxiv_2604_04553.Int.exists_isPosTwoBlockColoring_eq_reductionObjective`, `Papers.arxiv_2604_04553.Int.canonicalMixedColoring` |
| Sec. 5, Theorem 5.1 (multiplicative $(1 + o_k(1))$ cubic asymptotic) | `Asymptotics.lean` | `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_sub_cubic_isLittleO_neg`, `Papers.arxiv_2604_04553.Int.strictSchurMultiplicity_asymptotic_neg`, `Papers.arxiv_2604_04553.Int.tendsto_strictSchurMultiplicity_div_mainTerm_neg`, `Papers.arxiv_2604_04553.Int.tendsto_strictSchurMultiplicity_div_cubic_neg` |
| Sec. 5, Eq. (5.1) (proof of Theorem 5.1: uniform $O_t(N^2)$ remainder) | `Asymptotics.lean` | `Papers.arxiv_2604_04553.Int.exists_uniform_bound_reductionObjective_sub_pos` |

## Formalization Notes

Every theorem, proposition, and lemma statement in Gang Yang, Jinxia Liang, Yaping Mao, Chenxu
Yang, and Ayun Zhang, *On the minimum number of monochromatic solutions to the strict Schur
inequality in 2-colored integer intervals with negative left endpoint* (`arXiv:2604.04553v1`,
`Multiplicity_for_integers__1_.tex`) holds verbatim as stated.
Below we record two minor proof-step observations inside the proof of Theorem 4.5 (Section 4).
Neither affects the validity of Theorem 4.5 or any downstream result.

### 1. Color assignment at `0` in the witness construction (Section 4, proof of Theorem 4.5)

- **Compiled source location**: `Multiplicity_for_integers__1_.tex`
  (`arXiv:2604.04553v1`), Section 4, proof of Theorem 4.5, second bullet of the witness
  construction ("color $0$ by $\varepsilon$") and the subsequent equation
  $s(\Delta; 1 - t, n - t) = G_{t, N, a, \varepsilon}(q)$.
- **Observation**: In Section 4, the parameter $\varepsilon \in \{0, 1\}$ of a
  $2$-coloring $\Delta : [1 - t, n - t] \to \{0, 1\}$ is defined as the indicator that $0$ receives
  color $0$:
  $$\varepsilon = \begin{cases} 1, & \Delta(0) = 0, \\ 0, & \Delta(0) = 1. \end{cases}$$
  When constructing a coloring $\Delta$ realizing prescribed parameters
  $(\varepsilon, a, q) \in \{0, 1\} \times [0, t - 1] \times [0, \lfloor N / 2 \rfloor]$,
  assigning $\Delta(0) = \varepsilon$ literally gives $0$ color $1$ when $\varepsilon = 1$
  and color $0$ when $\varepsilon = 0$, which corresponds to parameter $1 - \varepsilon$ rather
  than $\varepsilon$. Assigning $\Delta(0) = 1 - \varepsilon$ (color $0$ when $\varepsilon = 1$,
  color $1$ when $\varepsilon = 0$) restores parameter $\varepsilon$ and yields
  $s(\Delta; 1 - t, n - t) = G_{t, N, a, \varepsilon}(q)$.
- **Concrete counterexample and repaired witness in Lean**:
  - `Papers.arxiv_2604_04553.Int.literal_zero_color_eps_discrepancy` (`ExactReduction.lean`): for
    $t = 2$, $n = 4$, $N = n - t = 2$, $a = 0$, $\varepsilon = 1$, and $q = 0$ (satisfying all
    standing assumptions $t \ge 2$, $n \ge t + 1$, $\varepsilon \in \{0, 1\}$,
    $0 \le a \le t - 1$, and $0 \le q \le \lfloor N / 2 \rfloor$), the literal assignment
    $\Delta(0) = \varepsilon = 1$ on $[-1, 2]$ gives $s(\Delta; -1, 2) = 13 \ne 6 = G_{2, 2, 0, 1}(0)$,
    whereas `Papers.arxiv_2604_04553.Int.canonicalMixedColoring 2 4 0 1 0` (setting $\Delta(0) = 1 - \varepsilon = 0$) has
    `zeroColorParam = 1` and satisfies $s(\Delta; -1, 2) = 6 = G_{2, 2, 0, 1}(0)$.
  - `Papers.arxiv_2604_04553.Int.monoStrictSchurCount_canonicalMixedColoring` and
    `Papers.arxiv_2604_04553.Int.exists_isPosTwoBlockColoring_eq_reductionObjective`
    (`ExactReduction.lean`) prove the general witness identity
    $s(\Delta; 1 - t, n - t) = G_{t, N, a, \varepsilon}(q)$ for all admissible $(t, n, a, \varepsilon, q)$.

### 2. Sufficiency vs. equivalence for `PPP` equality (Section 4, proof of Theorem 4.5)

- **Compiled source location**: `Multiplicity_for_integers__1_.tex`
  (`arXiv:2604.04553v1`), Section 4, proof of Theorem 4.5, Type $PPP$ discussion ("Equality holds
  exactly when the restriction of $\Delta$ to $P_N$ is the two-block coloring $[1, q]$ in color $0$,
  $[q + 1, N]$ in color $1$").
- **Observation**: Theorem 4.5 itself states only that equality is *attained* by a coloring whose
  positive part is the two-block coloring $[1, q]$ in color $0$ and $[q + 1, N]$ in color $1$, and
  only this sufficiency direction is used in the proof. The converse ("only if") direction in the
  in-proof remark does not hold for small $N$ when both positive blocks admit zero solutions.
- **Concrete counterexample and sufficiency lemma in Lean**:
  - `Papers.arxiv_2604_04553.Int.countPPP_eq_not_only_if_posTwoBlock` (`ExactReduction.lean`): for
    $t = 2$, $n = 5$, $N = n - t = 3$, and $q = 1 \le 3 / 2$, coloring $3$ with $0$ and $1, 2$ with
    $1$ on $[-1, 3]$ satisfies `posColorZeroCount Δ = 1` and
    $N_{PPP} = 0 = S(1, 1) + S(2, 3)$ while `¬ IsPosTwoBlockColoring 1 Δ`.
  - `Papers.arxiv_2604_04553.Int.countPPP_eq_of_isPosTwoBlockColoring` (`ExactReduction.lean`)
    proves the sufficiency direction $N_{PPP} = S(1, q) + S(q + 1, N)$ for every coloring
    satisfying `IsPosTwoBlockColoring q Δ`.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2604_04553/Defs.lean` | 886 |
| `Papers/arxiv_2604_04553/PositiveInterval.lean` | 1,481 |
| `Papers/arxiv_2604_04553/Nonpositive.lean` | 542 |
| `Papers/arxiv_2604_04553/ExactReduction.lean` | 999 |
| `Papers/arxiv_2604_04553/Asymptotics.lean` | 695 |
| `Papers/arxiv_2604_04553.lean` | 108 |
| **Total (`Papers/arxiv_2604_04553*`)** | **4,711** |
