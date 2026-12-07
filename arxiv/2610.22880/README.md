# Solving the Tikhonov Regularization of the Total Least Squares Problem by Matrix Simultaneous Diagonalization via Congruence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Van-Bong Nguyen and Thi Ngan Nguyen, *Solving the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous diagonalization via congruence* (`arXiv:2610.22880`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Van-Bong Nguyen and Thi Ngan Nguyen, *Solving the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous diagonalization via congruence* (`arXiv:2610.22880`, source file `13-03-26.tex`). Each discrepancy is accompanied by a compiling counterexample on genuine matrix carriers in the Lean 4 formalization and a sharp amended theorem proved under standard Lean axioms.

---

### 1. Omitted Nondegeneracy Hypothesis in Lemma 4 (`13-03-26.tex:585–605`), Theorem 4 (`13-03-26.tex:619–668`), and Corollary 1 (`13-03-26.tex:671–675`)

#### Source Statement
In Section 3 (`13-03-26.tex:585–591`, Lemma 4), the paper asserts that whenever $\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)$, the zero-$u$ fractional problem
$$
\inf_{v \in \mathbb{R}^s} \frac{v^\top W_3 v - 2 q^\top v + \alpha}{v^\top M_3 v + 1}
$$
has infimum $\lambda_{\min}(\bar{H}, \bar{M})$ and **is not attained**. Immediately afterward (`13-03-26.tex:619–625`, Theorem 4), the paper asserts under the same hypothesis $\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)$ that if problem Eq. (22) is attained at $(u^*, v^*)$, then **$u^* \neq 0$** and $\lambda_{\min}(\hat{H}, \hat{M}) < \lambda^* < \lambda_{\min}(\bar{H}, \bar{M})$, and Corollary 1 (`13-03-26.tex:671–675`) deduces that Eq. (22) is not attained whenever $\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)$.

#### Mathematical Explanation and Counterexample
Let $\mu := \lambda_{\min}(W_3, M_3)$ and let $N \in \mathrm{GL}_s(\mathbb{R})$ simultaneously diagonalize $(W_3, M_3)$ via congruence so that $N^\top M_3 N = I_s$ and $N^\top W_3 N = \mathrm{diag}(\eta_1, \dots, \eta_s)$ with $\eta_i \ge \mu$ for all $i$. Writing $\bar{q} = N^\top q$ and $v = N z$, the condition $\lambda_{\min}(\bar{H}, \bar{M}) = \mu$ forces $\bar{q}_i = 0$ whenever $\eta_i = \mu$ and yields the identity
$$
\frac{v^\top W_3 v - 2 q^\top v + \alpha}{v^\top M_3 v + 1} - \mu
= \frac{\sum_{\eta_i > \mu} (\eta_i - \mu)\!\left(z_i - \frac{\bar{q}_i}{\eta_i - \mu}\right)^2 + \left(\alpha - \mu - \sum_{\eta_i > \mu} \frac{\bar{q}_i^2}{\eta_i - \mu}\right)}{\|z\|^2 + 1}.
$$
When the spectral Schur gap $\alpha - \mu - \sum_{\eta_i > \mu} \bar{q}_i^2 / (\eta_i - \mu)$ vanishes (for example, when $W_3 = M_3 = I_s$, $q = 0$, and $\alpha = 1$), the zero-$u$ slice is identically equal to $\mu$ and is attained at every $v \in \mathbb{R}^s$.

- **Counterexample (`Papers.arxiv_2610_22880.counterexample_lemma4_and_theorem4_unrepaired` in `Papers/arxiv_2610_22880/FormatTwoExamples.lean`)**: Take $k = 1, s = 1$, $A_1 = D_1 = W_3 = (1)$, $M = I_2$, $p = q = 0$, and $\alpha = 1$. Then all standing hypotheses hold and $\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3) = 1$, yet:
  1. The zero-$u$ fractional objective $\frac{v^2 + 1}{v^2 + 1} = 1$ attains its global minimum $1$ at $v = 0$ (counterexample to the unqualified non-attainment claim of Lemma 4).
  2. The Format 2 objective $\mathcal{H}_2(u, v) = \frac{u^2 + v^2 + 1}{u^2 + v^2 + 1} + u^2 = 1 + u^2$ attains its global minimum $\lambda^* = 1$ at $(u^*, v^*) = (0, 0)$ with $u^* = 0$ and $\lambda_{\min}(\hat{H}, \hat{M}) = \lambda^* = \lambda_{\min}(\bar{H}, \bar{M}) = 1$ (counterexample to both the unqualified conclusions of Theorem 4 and the non-attainment claim of Corollary 1 at `13-03-26.tex:671–675`).

#### Sharp Amended Statements
Introduce the nondegeneracy predicate `IsZeroSliceStrictlyAboveMin W₃ q α M₃` requiring $\lambda_{\min}(W_3, M_3) < \frac{v^\top W_3 v - 2 q^\top v + \alpha}{v^\top M_3 v + 1}$ for all $v \in \mathbb{R}^s$ (characterized equivalently in `isZeroSliceStrictlyAboveMin_iff_schurGap_pos` by positivity of the spectral Schur gap $\alpha - \mu - \sum_{\eta_i > \mu} \bar{q}_i^2 / (\eta_i - \mu) > 0$). Under `IsZeroSliceStrictlyAboveMin W₃ q α M₃`:
- `lemma4_zero_slice_optVal_and_not_attained` (in `FormatTwoCritical.lean`) proves that the zero-$u$ slice has infimum $\lambda_{\min}(\bar{H}, \bar{M})$ and is not attained.
- `theorem4_attained_properties` (in `FormatTwoCritical.lean`) proves $u^* \neq 0$ whenever $(u^*, v^*)$ attains Eq. (22).
- `corollary1_not_attained_of_pencils_eq` (in `FormatTwoCritical.lean`) proves non-attainment when $\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)$.

---

### 2. Non-Strict Upper Inequality $\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})$ in Theorem 4 (`13-03-26.tex:619–668`)

#### Source Statement
In Theorem 4 (`13-03-26.tex:623`), even when $u^* \neq 0$, the paper states the strict upper inequality
$$
\lambda^* < \lambda_{\min}(\bar{H}, \bar{M}).
$$
In the proof (`13-03-26.tex:650–657`), the paper assumes $\lambda^* \ge \lambda_{\min}(\bar{H}, \bar{M})$ and writes
$$
\lambda_{\min}(\bar{H}, \bar{M}) \le \lambda^* = \mathcal{H}_2(u^*, v^*) < \min_{u = 0,\, v \in \mathbb{R}^s} \frac{v^\top W_3 v - 2 q^\top v + \alpha}{v^\top M_3 v + 1} = \lambda_{\min}(\bar{H}, \bar{M}),
$$
justifying the strict inequality by "$u^* \neq 0$". However, $\mathcal{H}_2(u^*, v^*)$ is evaluated at $(u^*, v^*)$ with $u^* \neq 0$, whereas the right-hand side is an infimum over $u = 0$ and $v \in \mathbb{R}^s$ that is not attained at any finite $v$.

#### Counterexample
- **Counterexample (`Papers.arxiv_2610_22880.counterexample_theorem4_strict_upper_bound` in `Papers/arxiv_2610_22880/FormatTwoExamples.lean`)**: Take $k = 1, s = 1$, $A_1 = \mathrm{diag}(7/4)$, $D_1 = \mathrm{diag}(1/4)$, $W_3 = \mathrm{diag}(1)$, $M = \mathrm{diag}(4, 1)$, $p = q = 0$, and $\alpha = 2$. Then:
  - $\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3) = 1$, and `IsZeroSliceStrictlyAboveMin` holds since $\frac{v^2 + 2}{v^2 + 1} = 1 + \frac{1}{v^2 + 1} > 1$ for all $v \in \mathbb{R}$.
  - For all $(u, v) \in \mathbb{R}^2$,
    $$
    \mathcal{H}_2(u, v) - 1 = \frac{\frac{7}{4} u^2 + v^2 + 2}{4 u^2 + v^2 + 1} + \frac{1}{4} u^2 - 1 = \frac{(u^2 - 1)^2 + \frac{1}{4} u^2 v^2}{4 u^2 + v^2 + 1} \ge 0,
    $$
    with equality if and only if $(u, v) = (\pm 1, 0)$.
  - Thus Eq. (22) is attained at $(u^*, v^*) = (1, 0)$ with $u^* = 1 \neq 0$, yet $\lambda^* = 1 = \lambda_{\min}(\bar{H}, \bar{M})$ (while $\lambda_{\min}(\hat{H}, \hat{M}) = 7/16 < 1 = \lambda^*$).

#### Sharp Amended Statement
In `theorem4_attained_properties` (in `FormatTwoCritical.lean`), the double inequality is stated sharply as
$$
\lambda_{\min}(\hat{H}, \hat{M}) < \lambda^* \le \lambda_{\min}(\bar{H}, \bar{M}),
$$
which still implies `corollary1_not_attained_of_pencils_eq` (Corollary 1, `13-03-26.tex:671–675`) whenever $\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)$ and `IsZeroSliceStrictlyAboveMin` holds.

---

### 3. Common-Kernel Hypothesis in the `(TRTLS)` Two-Format Reduction (`13-03-26.tex:699–703`)

#### Source Statement
In Section 3 (`13-03-26.tex:699–703`), when specializing `(P)` to `(TRTLS)` with $W = A^\top A$, $B = \rho L^\top L$ ($\rho > 0$), $a = A^\top b$, and $\alpha = \|b\|^2$, the paper states that if $\mathrm{rank}(A) < n$, then $W = A^\top A$ is singular and hence `(TRTLS)` can only be reformulated into Eq. (20) or Eq. (21) (excluding Eq. (22)).

#### Mathematical Explanation and Counterexample
By Lemma 1 (`13-03-26.tex:197–210`), Format 1 (Eq. (20)) and Format 3 (Eq. (21)) correspond to $r = n - k - s > 0$, i.e., a nontrivial common nullspace $\ker(W) \cap \ker(B) = \ker(A) \cap \ker(L) \neq \{0\}$. Having $\mathrm{rank}(A) < n$ ($\ker(A) \neq \{0\}$) and $B$ singular ($\ker(L) \neq \{0\}$) does not force $\ker(A) \cap \ker(L) \neq \{0\}$.

- **Counterexample (`Papers.arxiv_2610_22880.counterexample_rankA_lt_n_format2` in `Papers/arxiv_2610_22880/TrtlsReduction.lean`)**: On the overdetermined system with $m = 3 > 2 = n$ and $p = 1 \le 2$, take
  $$
  A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \\ 0 & 0 \end{pmatrix}, \qquad L = \begin{pmatrix} 1 & 0 \end{pmatrix}, \qquad b = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}, \qquad \rho = 1 > 0.
  $$
  Then $\mathrm{rank}(A) = 1 < 2 = n$ and $\mathrm{rank}(L) = 1$ (full row rank), both $A^\top A = \mathrm{diag}(0, 1)$ and $\rho L^\top L = \mathrm{diag}(1, 0)$ are singular, yet $\ker(A) \cap \ker(L) = \{0\}$ ($k = 1, s = 1, r = 0$). Hence `(TRTLS)` reduces to Format 2 (Eq. (22)) with $A_1 = 0$, $D_1 = W_3 = M = 1$, $p = 0$, $q = 1$, $\alpha = 1$, attains its global minimum $\lambda^* = 0$ at $(0, 1)^\top$, and no invertible $P \in \mathrm{GL}_2(\mathbb{R})$ congruence-transforms $(\rho L^\top L, A^\top A)$ into Eq. (9) or Eq. (10).

#### Sharp Amended Statement
In `trls_common_nullspace_two_format_reduction` (in `TrtlsReduction.lean`), assuming $\ker(A) \cap \ker(L) \neq \{0\}$ (`∃ x₀ ≠ 0, A *ᵥ x₀ = 0 ∧ L *ᵥ x₀ = 0`) alongside $\rho > 0$ and singularity of $\rho L^\top L$ rules out Format 2 and proves that `(TRTLS)` transforms exclusively into Format 1 (Eq. (20)) or Format 3 (Eq. (21)) with $r > 0$.

## Source & Attribution

- **Title**: *Solving the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous diagonalization via congruence*
- **Author(s)**: Van-Bong Nguyen, Thi Ngan Nguyen
- **Copyright**: Copyright © 2026 Van-Bong Nguyen, Thi Ngan Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22880 (`arXiv:2610.22880v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, counterexamples, and non-vacuity witnesses in this formalization are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Every compiled mathematical result in `13-03-26.tex` is formalized. In three places where the preprint's prose omitted a nondegeneracy/common-kernel hypothesis or stated a strict inequality that fails on boundary cases (Lemma 4 at `13-03-26.tex:585`, Theorem 4 at `13-03-26.tex:619`, Corollary 1 at `13-03-26.tex:671`, and the `(TRTLS)` two-format reduction at `13-03-26.tex:699–703`), the formalization proves the sharp amended statements and includes compiling counterexamples on genuine matrix carriers; see `## Formalization Notes` for full details.

## Module Overview

- **[`Defs.lean`](Papers/arxiv_2610_22880/Defs.lean)**: Constrained `(TRTLS)` objective (`trlsConstrainedObj`), unconstrained fractional objective (`trlsFractionalObj`), general fractional-quadratic objective `(P)` (`genTrlsObj`), reduced formats Eq. (20) (`format1Obj`), Eq. (21) (`format3Obj`), and Eq. (22) (`format2Obj`), zero-slice quotient (`format2ZeroSlice`), bordered matrix pencils $(\bar{H}, \bar{M})$ (`hbarMat`, `mbarMat`) and $(\hat{H}, \hat{M})$ (`hhatMat`, `mhatMat`), and attainment predicates (`probOptVal`, `IsProbAttained`).
- **[`Reformulation.lean`](Papers/arxiv_2610_22880/Reformulation.lean)**: Equivalence invariance (`probOptVal_comp_equiv`, `isMinOn_univ_comp_equiv_iff`, `isProbAttained_comp_equiv`), range characterization for nonnegative quadratic forms (`range_of_quad_linear_nonneg`), Section 2 simultaneous congruence diagonalization into three block formats (`lemma1_simultaneous_congruence_formats`, Lemma 1 at `13-03-26.tex:197`), congruence bridge lemmas (`genTrls_format1_congruence_bridge`, `genTrls_format3_congruence_bridge`, `genTrls_format2_congruence_bridge`), and congruence reduction of `(P)` (`genTrls_congruence_reduction`).
- **[`FormatOneAndThree.lean`](Papers/arxiv_2610_22880/FormatOneAndThree.lean)**: Complete characterization of global minimizers, attainment, and optimal value `0` for Format 1 (`format1_isMinOn_iff`, `format1_isProbAttained_iff`, `format1_probOptVal_of_attained`, Theorem 1 at `13-03-26.tex:323`) and Format 3 (`format3_isMinOn_iff`, `format3_isProbAttained_iff`, `format3_probOptVal_of_attained`, Theorem 2 at `13-03-26.tex:375`).
- **[`FormatTwoBounds.lean`](Papers/arxiv_2610_22880/FormatTwoBounds.lean)**: Upper bound $\lambda^* \le \lambda_{\min}(W_3, M_3)$ (`format2_probOptVal_le_pencilMinEigenvalue`), attainment when $\lambda^* < \lambda_{\min}(W_3, M_3)$ (`lemma2_attained_of_optVal_lt`, Lemma 2 at `13-03-26.tex:457`), bordered-pencil sufficient condition (`theorem3_attained_of_hbar_lt`, Theorem 3 at `13-03-26.tex:488`), and positivity of the zero-slice numerator and Schur term (`lemma3_zero_slice_num_pos_of_hbar_eq`, `lemma3_alpha_gt_sum_sq_div_of_hbar_eq`, Lemma 3 at `13-03-26.tex:554`).
- **[`FormatTwoCritical.lean`](Papers/arxiv_2610_22880/FormatTwoCritical.lean)**: Spectral Schur-gap nondegeneracy condition (`IsZeroSliceStrictlyAboveMin`, `isZeroSliceStrictlyAboveMin_iff_schurGap_pos`), amended Lemma 4 (`lemma4_zero_slice_optVal_and_not_attained`), amended Theorem 4 (`theorem4_attained_properties`), and amended Corollary 1 (`corollary1_not_attained_of_pencils_eq`).
- **[`FormatTwoExamples.lean`](Papers/arxiv_2610_22880/FormatTwoExamples.lean)**: Example 1 (`example1_format2_not_attained`), counterexamples for the omitted nondegeneracy and strict upper-bound hypotheses (`counterexample_lemma4_and_theorem4_unrepaired`, `counterexample_theorem4_strict_upper_bound`), and non-diagonal joint non-vacuity witness for Theorem 3 (`witness_theorem3_joint_nonvacuity`).
- **[`TrtlsEquiv.lean`](Papers/arxiv_2610_22880/TrtlsEquiv.lean)**: Closed-form inner perturbation (`trlsMinDeltaA`, `trlsMinDeltab`), feasibility and norm equality (`trlsMinPerturb_feasible`, `trlsConstrainedObj_minPerturb_eq`), equivalence between constrained and fractional `(TRTLS)` (`trlsConstrained_optVal_eq`, `trlsConstrained_attained_iff_fractional`), and identification with `(P)` (`trlsFractionalObj_eq_genTrlsObj`).
- **[`TrtlsReduction.lean`](Papers/arxiv_2610_22880/TrtlsReduction.lean)**: Repaired two-format reduction under common nullspace (`trls_common_nullspace_two_format_reduction`), Section 3 Item 1 characterization (`trls_format1_isMinOn_iff`, `trls_format1_isProbAttained_iff`, `trls_format1_probOptVal_of_attained`), Corollary 2 (`corollary2_trls_format3_isMinOn_iff`, `corollary2_trls_format3_isProbAttained_iff`, `corollary2_trls_format3_probOptVal_of_attained`), overdetermined `m=3, n=2` counterexample (`counterexample_rankA_lt_n_format2`), and joint non-vacuity witness (`witness_trls_joint_nonvacuity`).
- **`## Formalization Notes`**: Detailed mathematical notes and compiling counterexamples for the three statement refinements.

Supporting library modules added in `PaperLib/`:
- [`PaperLib/Analysis/Matrix/PsdSimultaneousCongruence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/PsdSimultaneousCongruence.lean): Simultaneous congruence diagonalization and three-block normal form for pairs of real positive-semidefinite matrices.
- [`PaperLib/Analysis/Matrix/PencilMinEigenvalue.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/PencilMinEigenvalue.lean): Minimum generalized eigenvalue `Matrix.pencilMinEigenvalue` for definite real symmetric matrix pencils, variational bounds, congruence invariance, diagonal formula, and bordered principal-submatrix interlacing.
- [`PaperLib/LinearAlgebra/Matrix/BlockBorder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/BlockBorder.lean): Symmetric bordered matrix construction and quadratic-form identities.
