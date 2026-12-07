# The Curious Case of Reversible Elementary Second Order Cellular Automaton 115

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper **The Curious Case of Reversible Elementary Second Order Cellular Automaton 115** by Enrico Formenti and Supreeti Kamilya (`arXiv:2606.13159v1`, EPTCS 445, 2026, pp. 95–103).

## Formalization Notes

The notes below record three minor statement/convention discrepancies identified while formalizing the compiled LaTeX source (`RESOCA115-revised.tex`) of Enrico Formenti and Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*, `arXiv:2606.13159v1` (EPTCS 445, 2026, pp. 95–103). None of these affects the paper's main results (Theorem 1, Lemma 1, Propositions 1–5), all of which hold as stated.

### 1. Lemma 5 (Section 4, `RESOCA115-revised.tex` lines 476–495)

- **Compiled source (`arXiv:2606.13159v1`)**: Lemma 5 assumes $b_i = c_i = 0$ for all $i < 0$ and $b_0 = c_0 = 1$, and states that for all $t \ge 3$,
  \[
    d^t_{-1} = \begin{cases}
      d^{t-1}_0 & \text{if } t \equiv 0 \pmod 3, \\
      1 & \text{if } t \equiv 1 \pmod 3, \\
      1 - (d^{t-1}_1 + d^{t-2}_0) & \text{if } t \equiv 2 \pmod 3.
    \end{cases}
  \]
- **Note**:
  1. In the proof of Theorem 1 (`RESOCA115-revised.tex` lines 511–516), the three disjoint boundary cases at cell $0$ are Case 1 ($b_0 = 0, c_0 = 1$, Lemma 2), Case 2 ($b_0 = 1, c_0 = 0$, citing Lemma 5), and Case 3 ($b_0 = 1, c_0 = 1$, Lemma 4). In Lemma 5's statement, the hypothesis was copied from Lemma 4 as $b_0 = c_0 = 1$ instead of the intended Case 2 hypothesis $b_0 = 1, c_0 = 0$.
  2. On the right-hand side of the recurrence for $d^t_{-1}$, the spatial indices were copied from Lemma 4's recurrence for $d^t_0$ without shifting by $-1$ (writing $d^{t-1}_0$ instead of $d^{t-1}_{-1}$ when $t \equiv 0 \pmod 3$, and $1 - (d^{t-1}_1 + d^{t-2}_0)$ instead of $1 - (d^{t-1}_0 + d^{t-2}_{-1})$ when $t \equiv 2 \pmod 3$).
- **Counterexample (`Papers.arxiv_2606_13159.lemma_periodicity_4_source_counterexample` in `Periodicity.lean`)**:
  - Under the literal hypothesis $b_0 = c_0 = 1$, the finite configuration $(\underline{u}, \underline{u})$ at $t = 3$ satisfies $d^3_{-1} = 0 \ne 1 = d^2_0$.
  - Under the Case 2 hypothesis $b_0 = 1, c_0 = 0$, the finite configuration $(\underline{u}, \underline{0})$ at $t = 5$ satisfies $d^5_{-1} = 0$, whereas $1 - (d^4_1 + d^3_0) = 1 - (1 + 1) = 1 \pmod 2$.
- **Amended statement (`Papers.arxiv_2606_13159.lemma_periodicity_4_repaired` in `Periodicity.lean`)**: Under $b_i = c_i = 0$ for all $i < 0$, $b_0 = 1$, and $c_0 = 0$, every column $i \le -2$ follows the background sequence for all $t \in \mathbb{N}$ (including $t = 0, 1, 2$), and for all $t \ge 2$,
  \[
    d^t_{-1} = \begin{cases}
      d^{t-1}_{-1} & \text{if } t \equiv 0 \pmod 3, \\
      1 & \text{if } t \equiv 1 \pmod 3, \\
      1 - (d^{t-1}_0 + d^{t-2}_{-1}) & \text{if } t \equiv 2 \pmod 3.
    \end{cases}
  \]

### 2. Corollary 1 (Section 4, `RESOCA115-revised.tex` lines 523–536)

- **Compiled source (`arXiv:2606.13159v1`)**: For any finite configuration $\vec{c}$, Corollary 1 states $\forall t \in \mathbb{N},\; \max \vec{c} = \max f^t(\vec{c})$, $\forall t \in \mathbb{N} \setminus \{0\},\; \min f(\vec{c}) = \min f^t(\vec{c})$, and $\min f(\vec{c}) - \min \vec{c} \le 1$.
- **Note**:
  1. In Section 2.1, $\min c$ and $\max c$ are defined for finite configurations via $\{i \in \mathbb{Z} \mid c_i = 1\}$. For any finite configuration $\vec{c}$, $f^t(\vec{c})$ is itself a finite configuration if and only if $3 \mid t$ (`Papers.arxiv_2606_13159.isFinitePair_iterate_iff` and `Papers.arxiv_2606_13159.cor_max_min_not_finite_at_one` in `SupportBounds.lean`), because the background state has infinitely many $1$s in component $2$ when $t \equiv 1 \pmod 3$ and in component $1$ when $t \equiv 2 \pmod 3$. Measuring position relative to the time-$t$ background pair (`Papers.arxiv_2606_13159.nonBgSupport t`) agrees identically with the finite $1$-support whenever $3 \mid t$ and extends naturally to all $t \in \mathbb{N}$.
  2. Even on the non-background support, and even when restricted to multiples of $3$ where $f^t(\vec{c})$ is finite (including on pairs where both components have nonempty finite $1$-support), the minimum coordinate is not constant for $t \ge 1$: for $\vec{c} = (\underline{0}, \underline{u})$ (`Papers.arxiv_2606_13159.cor_min_not_const_counterexample`) as well as $\vec{c} = (\sigma^{-12}(\underline{u}), \underline{u})$ (`Papers.arxiv_2606_13159.cor_pairMin_not_const_nonempty_counterexample`), the minimum coordinate at $t = 3$ is $-1$, whereas at $t = 9$ it returns to $0$.
- **Amended statements (`Papers.arxiv_2606_13159.nonBgMax_iterate_eq`, `Papers.arxiv_2606_13159.nonBgMin_iterate_bounds`, `Papers.arxiv_2606_13159.pairMax_iterate_mul_three`, and `Papers.arxiv_2606_13159.pairMin_iterate_mul_three_bounds` in `SupportBounds.lean`)**: For every nonzero finite configuration pair $\vec{c}$ and every $t \in \mathbb{N}$, the non-background support of $f^t(\vec{c})$ is finite and nonempty, its maximum coordinate is invariant ($\max_{\mathrm{nb}}(f^t(\vec{c})) = \max \vec{c}$), and its minimum coordinate satisfies the two-sided bound
  \[
    \min \vec{c} - 1 \le \min_{\mathrm{nb}}(f^t(\vec{c})) \le \min \vec{c} + 1,
  \]
  specializing directly to `pairMax` and `pairMin` at all times $t = 3k$.

### 3. Shift-Offset Direction in the Merge Construction (Section 5, `RESOCA115-revised.tex` lines 556–557)

- **Compiled source (`arXiv:2606.13159v1`)**: Section 5 defines "$u$ as the largest integer such that $\max \sigma^u(\vec{c}_1) \le -3$ and $v$ as the least integer such that $\min \sigma^v(\vec{c}_2) \ge 3$."
- **Note**: In Section 4 (Remark 1 on line 452 and the proof of Theorem 1 on line 501), $\sigma$ is the standard left shift $\sigma(c)_i = c_{i+1}$ (so that shifting by $u = \min \vec{c}$ moves $\min \sigma^u(\vec{c})$ to $0$). Under $\sigma^u(c)_i = c_{i+u}$, $\max \sigma^u(\vec{c}_1) = \max \vec{c}_1 - u$ and $\min \sigma^v(\vec{c}_2) = \min \vec{c}_2 - v$, reversing the order on shift exponents: $\{u \in \mathbb{Z} \mid \max \sigma^u(\vec{c}_1) \le -3\} = [\max \vec{c}_1 + 3, \infty)$ is unbounded above and has *least* integer $u = \max \vec{c}_1 + 3$ (equivalently, largest spatial translation $-u$), while $\{v \in \mathbb{Z} \mid \min \sigma^v(\vec{c}_2) \ge 3\} = (-\infty, \min \vec{c}_2 - 3]$ is unbounded below and has *greatest* integer $v = \min \vec{c}_2 - 3$ (equivalently, least spatial translation $-v$).
- **Witness (`Papers.arxiv_2606_13159.mergeShift_order_reversal_witness` in `Merge.lean`)**: On the nonzero finite pair $\vec{c} = (\underline{u}, \underline{u})$, $\{u \in \mathbb{Z} \mid \max \sigma^u(\vec{c}) \le -3\} = [3, \infty)$ is not bounded above and has least element $3$, and $\{v \in \mathbb{Z} \mid 3 \le \min \sigma^v(\vec{c})\} = (-\infty, -3]$ is not bounded below and has greatest element $-3$.
- **Amended statements (`Papers.arxiv_2606_13159.minimalPeriod_mergePair` and `Papers.arxiv_2606_13159.minimalPeriod_splicePair_shiftPair` in `Merge.lean`)**: Taking the unique boundary-attaining offsets $u = \max \vec{c}_1 + 3$ (`mergeShiftLeft`, achieving $\max \sigma^u(\vec{c}_1) = -3$) and $v = \min \vec{c}_2 - 3$ (`mergeShiftRight`, achieving $\min \sigma^v(\vec{c}_2) = 3$) — and more generally, taking *any* $(u, v) \in \mathbb{Z}^2$ with $\max \sigma^u(\vec{c}_1) \le -3$ and $\min \sigma^v(\vec{c}_2) \ge 3$ — yields a finite configuration pair of minimal period $\mathrm{lcm}(p, q)$.

## Source & Attribution

- **Title**: The Curious Case of Reversible Elementary Second Order Cellular Automaton 115
- **Authors**: Enrico Formenti and Supreeti Kamilya
- **Copyright**: Copyright © 2026 Enrico Formenti and Supreeti Kamilya (retained under the source license)
- **Source**: https://arxiv.org/abs/2606.13159v1 (`arXiv:2606.13159v1`); published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 445, 2026, pp. 95–103, https://doi.org/10.4204/EPTCS.445.12
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2606.13159.lean` and `Papers/arxiv-2606.13159/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the mathematical definitions, statements, and arguments of `arXiv:2606.13159v1`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All proved definitions, lemmas, propositions, theorems, and corollaries in the compiled LaTeX source (`arXiv:2606.13159v1`, Sections 1–7) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` declarations, with zero custom axioms or external megatheorems. The paper's open questions and conjectures in Sections 3 and 6.3 are formalized as explicit `Prop` definitions, accompanied by proved logical equivalences, conditional implications, divisibility and base-$4$ sum identities, and verified initial cases. Three minor typographical/sign-convention discrepancies in Lemma 5 (Section 4), Corollary 1 (Section 4), and the shift-offset wording of Section 5 are documented with compiling witnesses and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`) & Section 3 (`The RESOCA 115` definitions) | `Papers/arxiv_2606_13159/Defs.lean` | Binary configurations $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ (`BinConfig`, `BinConfigPair`), spatial shifts (`shiftConfig`, `shiftPair`), EHOCA and the 256 Wolfram-numbered ECA rules (`ehocaGlobal`, `ecaLocalRule`, `ecaLocalRule_bijective_fin256`, `ecaGlobal`, `rule115`), bijective RESOCA global maps and CA conjugacies (`resocaGlobalEquiv`, `pairToProdEquiv_resocaGlobal`, `pairToProdEquiv_resocaGlobalInv`, `resoca115Equiv`), finite support (`IsFiniteConfig`, `IsFinitePair`, `pairMin`, `pairMax`), background evolution (`bgBit`, `bgPair`), and period sets (`IsPeriod`, `periodSet`, `reducedPeriodSet`, `AreTwinPeriods`). |
| Section 3 (Theorem 1, Lemma 1) & Section 4 (`Periodicity of finite configurations`, Lemmas 2–5) | `Papers/arxiv_2606_13159/Periodicity.lean` | Boundary propagation lemmas (`lemma_periodicity_1`, `lemma_periodicity_2`, `lemma_periodicity_2_all_pos`, `lemma_periodicity_3`, `lemma_periodicity_4_repaired`), periodicity of all finite configurations (`finite_pair_periodic`), and period divisibility by $3$ with $p \ge 3$ (`period_ge_three_and_three_dvd`, `periodSet_eq_image_three_mul`). |
| Section 4 (Corollary 1) | `Papers/arxiv_2606_13159/SupportBounds.lean` | Exact characterization of finite iterates (`isFinitePair_iterate_iff`: $f^t(\vec{c})$ is finite iff $3 \mid t$), invariance of maximum coordinate (`nonBgMax_iterate_eq`, `pairMax_iterate_mul_three`), and sharp $[\min \vec{c} - 1, \min \vec{c} + 1]$ bounds on minimum coordinate (`nonBgMin_iterate_bounds`, `pairMin_iterate_mul_three_bounds`). |
| Section 3 (Propositions 1–2) & Section 5 (`The merge construction`) | `Papers/arxiv_2606_13159/Merge.lean` | Spatial splicing and the merge construction (`splicePair`, `mergePair`), exact $\mathrm{lcm}(p, q)$ period theorems (`minimalPeriod_splicePair_shiftPair`, `minimalPeriod_mergePair`, `isPeriod_lcm`), period-6 witness (`minimalPeriod_unit_blockFive`, `isPeriod_six`), and twin-period period generation (`twin_periods_new_period`). |
| Section 6 (`Families of configurations and their period functions`) | `Papers/arxiv_2606_13159/Families.lean` | Centered odd-length word configurations (`centeredWordConfig`, `familyPair`), exact period functions for $10^{2k-1}1$ (`period_familySparsePair`) and $1^{2k+1}$ (`period_familyOnesPair`), and the $1(01)^k$ family (`familyAltPair`, with verified initial cases $k = 0, 1, 2$). |
| Sections 3 & 6.3 (Questions & Conjectures) | `Papers/arxiv_2606_13159/Conjectures.lean` | Formal `Prop` definitions for Question 1 / 1\* (`AllPositiveMultiplesOfThreeArePeriods`, `ReducedPeriodSetEqPosNat`, proved equivalent), Question 2 (`PeriodSquareQuestion`), Conjecture 1 (`NextTwinPeriodConjecture`, with conditional proof `not_isPeriod_nine_of_nextTwinPeriodConjecture`), Question 3 (`ReducedPeriodSetSyndeticQuestion` via `Set.IsAddSyndeticSet`, `ReducedPeriodSetThickQuestion` via `Set.IsAddThickSet`), and Conjectures 2–3 (`FamilyAltOddPeriodConjecture`, `FamilyAltEvenPeriodConjecture`, `altEvenBase4Formula_eq`). |
