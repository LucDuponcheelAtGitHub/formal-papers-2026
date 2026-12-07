# Dekker's Floating Point Number System and Compensated Summation Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of `arXiv:2602.19452v1`, proved under standard
Lean axioms inside `namespace Papers.arxiv_2602_19452`.

## Source & Attribution

- **Title**: *Dekker's floating point number system and compensated summation algorithms*
- **Author(s)**: Longfei Gao, Frimpong Baidoo
- **Copyright**: Copyright © 2026 Longfei Gao, Frimpong Baidoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19452 (`arXiv:2602.19452v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, preparatory rounding and addition lemmas, error-free transformation
theorems and corollaries, compensated summation algorithms, step-by-step error propagation
recurrences, forward error bounds (including uncompensated, 3op-compensated, single-6op,
double-6op, and triple-6op summation), and symbolic pedagogical separation examples in Sections 2,
3, 4, and 5.1 of `arXiv:2602.19452v1` (together with the reference-sum triangle inequality and
IEEE unit-roundoff scaling relations of Remark 10 in Section 5.2 and the input-perturbation error
bound corollary of Section 5.3) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. The empirical
random-bit Monte Carlo tables of Section 5.2 (Tables 1–4) and the empirical single-precision
figure-eight three-body orbit plots of Section 5.3 (Figures 4–8) are numerical experiments and are
not formalized. Minor boundary conditions and tie-breaking nuances in the compiled statements
(Theorem 3.1 radix range, Lemma 3.5 zero-output boundary, Lemma 2.8 tie-breaking symmetry, and
Eq. 46 primary-sum `s_n` constant under arbitrary nearest rounding) are documented collegially with
concrete counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Formalization Notes

1. **Radix condition in Theorem 3.1 (`\label{thm:3opEFTadditionDekker}`, `main.tex` lines 1025–1035, 1184–1186, `arXiv:2602.19452v1`)**:
   - Section 2.1 defines Dekker's floating-point system $\mathbb{D}$ for arbitrary radix $\beta > 1$, whereas Theorem 3.1 quantifies over $\mathbb{D}$ without restricting $\beta$ in its statement while Case 4 of the proof specializes to $\beta = 2$ to deduce $|\omega| \le \frac{1}{2}\beta + (M - 1) = M$.
   - `Papers.arxiv_2602_19452.exists_add3op_not_eft_decimal` (`Papers/arxiv_2602_19452/ThreeOpEFT.lean`) provides a concrete counterexample for $\beta = 10$ on `decimalExampleFormat` ($\beta = 10$, $t = 2$, $x = 99$, $y = 99$, where `add3op fl 99 99` sums to $199 \neq 198$ for every `IsOptimalRound` operator `fl`).
   - `Papers.arxiv_2602_19452.add3op_eft` proves Theorem 3.1 for binary formats ($\beta = 2$), and `Papers.arxiv_2602_19452.add3op_eft_of_base_le_three` proves the sharp radix range $\beta \le 3$ noted by Dekker (1971).

2. **Zero-output boundary case in Lemma 3.5 (`\label{lemma:bound_on_rounding_with_rounding_output}`, `main.tex` lines 1800–1836, `arXiv:2602.19452v1`)**:
   - Under Definition 2.2 (`main.tex` lines 343–345), subnormal numbers are strictly nonzero, so $0$ is neither normal nor subnormal, whereas the proof of Lemma 3.5 (`main.tex` line 1825) uses a normal representation of $z = \mathrm{fl}(\tilde{z})$ ($|m(z)| \ge \beta^{t-1}$).
   - `Papers.arxiv_2602_19452.exists_not_abs_round_sub_le_unitRoundoff_at_zero` (`Papers/arxiv_2602_19452/ThreeOpEFT.lean`) exhibits $\tilde{z} = 2^{-5}$ on `exampleFormat` ($\beta = 2$, $t = 3$, $E_{\min} = -3$, $E_{\max} = 0$), which rounds to $z = 0$ with $|z - \tilde{z}| = 2^{-5} > 0 = \epsilon |z|$.
   - `Papers.arxiv_2602_19452.abs_round_sub_le_unitRoundoff_mul_abs` (and `abs_round_sub_le_unitRoundoff_mul_abs_of_isNormal`) establishes $|z - \tilde{z}| \le \epsilon |z|$ under the sharp hypothesis $z \neq 0$ and $\neg F.\mathrm{IsSubnormal}\,z$; downstream Lemma 3.6 (`abs_flAdd_sub_bounds_output`) and Corollary 3.7 (`add3op_snd_bounds_output`, `add6op_snd_bounds_output`) hold unconditionally at $z = 0$ via Lemma 2.15.

3. **Leading constant for the primary sum $s_n$ in 3-op compensated summation (`\label{forwardErrorBoundRecursiveSummation3op}`, Eq. (46), `main.tex` lines 2060–2068, `arXiv:2602.19452v1`)**:
   - Under Section 4's generic nearest-rounding hypothesis (`main.tex` line 1954, Rule 2.6 / `IsOptimalRound`, without constraining tie-breaking on midpoints), the compensated pair sum satisfies `|(compSum3op fl x).1 + (compSum3op fl x).2 - ∑ i, x i| ≤ (2 * F.unitRoundoff + 96 * n * F.unitRoundoff ^ 2) * ∑ i, |x i|` (`abs_compSum3op_add_sub_sum_le`).
   - However, when returning only the primary accumulator $s_n = (\mathrm{compSum3op}\,fl\,x).1$ under arbitrary `IsOptimalRound F.dekkerSet fl` tie-breaking, `Papers.arxiv_2602_19452.exists_compSum3op_fst_sub_sum_gt_two_unitRoundoff` (`Papers/arxiv_2602_19452/CompensatedAlgorithms.lean`) constructs a 5-term non-overflowing `binary32Format` instance where `|(compSum3op fl x).1 - ∑ i, x i| > (2 * ε + 1000 * 5 * ε ^ 2) * ∑ i, |x i|` (approaching $\frac{5}{2}\epsilon \sum |x_i|$ as precision increases).
   - `Papers.arxiv_2602_19452.abs_compSum3op_fst_sub_sum_le` proves the sharp general repaired bound `(3 * F.unitRoundoff + 96 * n * F.unitRoundoff ^ 2) * ∑ i, |x i|` for every `IsOptimalRound` operator (tightened from the arbitrary $1+\delta$-perturbation constant $30\epsilon$).

4. **Tie-breaking negation symmetry in Lemma 2.8 (`\label{lemma:Monotonicity}`, `main.tex` lines 677–735, invoking Lemma 2.7 `\label{lemma:Symmetry}`, lines 639–672, `arXiv:2602.19452v1`)**:
   - Lemma 2.8 states $|fl(x)| \le |fl(y)|$ for $x, y \in \mathbb{R}$ satisfying $|x| \le |y|$, relying in line 684 on Lemma 2.7 (`fl(-x) = -fl(x)`, which `main.tex` line 675 notes requires symmetric midpoint tie-breaking). `Papers.arxiv_2602_19452.exists_not_abs_optimalRound_le_of_abs_le` and `roundWith_roundUpTie_not_neg_symm` (`Papers/arxiv_2602_19452/Rounding.lean`) exhibit asymmetric midpoint tie-breaking where $|x| \le |y|$ does not imply $|fl(x)| \le |fl(y)|$, while `abs_optimalRound_le_of_abs_le` and `DekkerFormat.abs_rn_le_of_abs_le` prove the bound under explicit symmetry (`optimalRound_neg_of_tie_symm`, `F.rn`).

## Module Structure

| Source Section (`arXiv:2602.19452v1`) | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Shared Higham $\gamma_n$ and Kahan summation prerequisites | `PaperLib/NumericalAnalysis/FloatingPoint/ErrorConstant.lean`, `PaperLib/NumericalAnalysis/FloatingPoint/CompensatedSum.lean` | Higham's $\gamma_n(u) = \frac{nu}{1 - nu}$ calculus and Kahan 3op compensated summation error bounds |
| Section 2.1 (Eqs. 1–7, Lemma 2.1, Def 2.2, Lemma 2.3) | `Papers/arxiv_2602_19452/DekkerFormat.lean` | Dekker floating-point formats and representations, bin shifting and overlap, uniqueness of normal representations, subnormal characterization, equivalence with the proto-IEEE number set, IEEE `binary32`/`binary64`/`extended80` formats, and bridges to `FloatingPoint.IsBinaryFloat` / `FloatingPoint.IsFiniteBinaryFloat` |
| Sections 2.2–2.4 (Defs 2.4–2.5, Rule 2.6, Lemmas 2.7–2.15) | `Papers/arxiv_2602_19452/Rounding.lean` | Faithful and optimal rounding with overflow clipping, minimal-exponent bin rounding and ties-to-even (`rn`), symmetry and monotonicity, floor/ceiling closest-neighbor bracket, integer-mantissa rounding reduction, exponent upper bound for rounded sums, and exact addition/subtraction criteria |
| Section 3 (Theorem 3.1, Remark 5, Lemmas 3.5, 3.6, 3.8, Corollaries 3.7 & 3.9 (3op)) | `Papers/arxiv_2602_19452/ThreeOpEFT.lean` | Dekker's 3-operation addition EFT (`add3op`) for binary and $\beta \le 3$ formats, comparison with magnitude ordering, decimal $\beta = 10$ counterexample, output-relative and input-relative rounding bounds under `IsOptimalRound`, and bridge to `FloatingPoint.IsFloatRound` |
| Section 3 (Lemmas 3.3 & 3.4, Remark 6) | `Papers/arxiv_2602_19452/IntervalRounding.lean` | Normal-exponent and difference-set characterizations for rounding in $[y \pm \frac{1}{2}\beta^{e(y)}]$ and $[y \pm \beta^{e(y)}]$ ($t > 1$), plus the $t = 1$ Case 4 analysis of Remark 6 |
| Section 3 (Theorem 3.2, Corollaries 3.7 & 3.9 (6op)) & Section 4 defs | `Papers/arxiv_2602_19452/SixOpEFT.lean` | Unconditional binary 6-operation addition EFT (`add6op`) across all normal, subnormal, $t = 1$, and overflow regimes under `IsOptimalRound`; compensation error bounds; and executable definitions of Algorithms 1–5 (`recSum`, `compSum3op`, `compSum6op`, `compSumDouble6op`, `compSumTriple6op`) |
| Section 4 (Eqs. 44–45, 47–67) | `Papers/arxiv_2602_19452/SummationBounds.lean` | Step-by-step perturbation recurrences, closed-form product characterizations, Higham $\theta_{n-k}$ representations, and sharp and concise forward error bounds for $s_n + e_n$ and $s_n$ across uncompensated, single-6op, double-6op, and triple-6op summation |
| Section 4 end-to-end (incl. Eq. 46), Section 5.2 (Remark 10), & Section 5.3 input-perturbation bound | `Papers/arxiv_2602_19452/CompensatedAlgorithms.lean` | Stepwise no-overflow predicates on Dekker traces, perturbation realization theorems (including `compSum3op` via `FloatingPoint.kahanSum`), end-to-end forward error bounds directly on `F.dekkerSet` (incl. $3\varepsilon + 96n\varepsilon^2$ on $s_n$ and `binary32Format` counterexample to $2\varepsilon$), reference-sum validation inequality, Section 5.3 input-perturbation error bound corollary, and IEEE `binary32`/`binary64` joint non-vacuity checks |
| Section 5.1 | `Papers/arxiv_2602_19452/PedagogicalExamples.lean` | Symbolic parameterized proofs for $2^{t+k-1} \pm 1$ absorption, `add3op` order sensitivity versus `add6op` order invariance, the 3-term sequence $[2^{t+1}, -1, -1]$, and the 4-term cancellation sequence $[1, 2^{t+1}, -2^{t+1}, -1]$ separating single-6op from double-6op and triple-6op summation (`compSumDouble6op_pedagogicalSeq4_of_optimal`) |
