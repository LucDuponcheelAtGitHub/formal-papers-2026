# On the Order of Runge Kutta Methods Reusing Last Stage (`arXiv:2607.06788`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source reviewed: Manuel Calvo, Juan I. Montijano, and Luis Rández, *On the order of Runge Kutta
methods reusing last stage* (`arXiv:2607.06788v1`, `RK_ReusedStageV4.tex`).

### Statement Discrepancies (with Lean Counterexamples & Repairs)

Each item below identifies a statement or printed formula in `RK_ReusedStageV4.tex` (`arXiv:2607.06788v1`)
that does not hold as written under the paper's standing assumptions, together with a compiling
Lean counterexample on genuine `ButcherTableau` instances and the amended theorem.

#### 1. Sign of $M(e b^T - A)e$ in Table 1 for $f'f'f'f$ (line 444)

- **Source statement**: Table 1 (row $F(\tau) = f'f'f'f$) writes
  $\varphi_r(\tau) = (b - a)^T \bigl[(-M + e b^T - A)^2 (e - c) + M(e b^T - A) e\bigr]$ for
  $r \ge 3$.
- **Note**: Expanding $\varphi_r([[[f]]]) = (-r)^4 \bar{b}^{(r)T} (\bar{A}^{(r)})^3 e^{(r)}$
  for $r \ge 3$ and $2 \le s$ gives $- M(e b^T - A)e$ rather than $+ M(e b^T - A)e$:
  $$\varphi_r([[[f]]]) = (b - a)^T \bigl[(-M + e b^T - A)^2 (e - c) - M(e b^T - A) e\bigr].$$
- **Counterexample**: On the 2-stage explicit Heun tableau `heunTableau` ($s = 2$, $c_2 = 1$,
  order $2$), `heunTableau_rkrlsVarphi_tall4` (`Papers/arxiv_2607_06788/AdjointInvariance.lean`)
  proves $\varphi_3([[[f]]]) = \varphi_4([[[f]]]) = 3/8$, whereas the printed $+M(eb^T - A)e$ term
  yields $-1/8$.
- **Formalized statement**: `ButcherTableau.rkrlsVarphi_tall4` in
  `Papers/arxiv_2607_06788/AdjointInvariance.lean`.

#### 2. Missing $a^T c = 1/2$ Hypothesis for $n \ge 3$ in Lemma 3 Item 4 (line 664)

- **Source statement**: Item 4 of Lemma 3 asserts that if $(A, b)$ has order $p \ge 2$ and
  $(a - b)^T A c = 0$, then $M^{(n)} A^{(n)} c^{(n)} = 0$ for all $n$.
- **Note**: For $1 \le I < n$, the stage-$0$ entry in block $I$ of
  $M^{(n)} A^{(n)} c^{(n)}$ equals
  $$\frac{(I - 1)(a - b)^T c + (a - b)^T A c}{n^3}$$
  (`ButcherTableau.rkrlsPerturbMatrix_mulVec_composed_nodes_block_zero`). Hence $(a - b)^T A c = 0$
  suffices for $n \le 2$, whereas for $n \ge 3$ one also needs $(a - b)^T c = 0$ (equivalently
  $a^T c = b^T c = 1/2$). Note that Theorem 4 item 4 only uses
  $(b^{(n)})^T M^{(n)} A^{(n)} c^{(n)} = 0$ when $b_1 = 0$ (where $(b^{(n)})^T M^{(n)} = 0$ by
  Lemma 3 item 1) or when $a^T c = 1/2$ holds alongside $a^T A c = 1/6$.
- **Counterexample**: `exists_rkrlsPerturbMatrix_mulVec_composed_nodes_ne_zero`
  (`Papers/arxiv_2607_06788/OrderConditions.lean`) constructs an explicit, node-consistent 3-stage
  order-2 tableau with $c_3 = 1$ and $(a - b)^T A c = 0$ satisfying
  $M^{(3)} A^{(3)} c^{(3)} \ne 0$.
- **Formalized statement**: `ButcherTableau.rkrlsPerturbMatrix_mulVec_composed_nodes_eq_zero` in
  `Papers/arxiv_2607_06788/OrderConditions.lean` (requiring $a^T c = 1/2 \vee n \le 2$).

#### 3. Printed $b_2$ Weight in the 2-Stage Family (§3.1, line 863)

- **Source statement**: Section 3.1 writes $b_1 = 1 - b_2$, $b_2 = 1 / c_2$ for the one-parameter
  2-stage order-2 family.
- **Note**: Order-2 quadrature $\sum b_i c_i = 1/2$ requires $b_2 = 1 / (2 c_2)$ rather than
  $b_2 = 1 / c_2$.
- **Counterexample**: `not_rk2Family_printed_isOrder_two`
  (`Papers/arxiv_2607_06788/MethodFamilies.lean`) verifies that at $c_2 = 1$, setting
  $b_2 = 1 / c_2 = 1$ and $b_1 = 0$ produces an explicit, node-consistent 2-stage tableau that
  fails order $2$.
- **Formalized statement**: `rk2FamilyTableau` and `rk2FamilyTableau_isOrder_two` in
  `Papers/arxiv_2607_06788/MethodFamilies.lean`.

#### 4. Vanishing of $(b^T A)_1$ at `New3` in the 3-Stage Family (§3.2, line 884)

- **Source statement**: Section 3.2 states that none of the $s = 3$, $p = 3$, $c_3 = 1$ methods
  satisfies $(b^T A)_1 = 0$ (index `0` in 0-based `Fin 3`).
- **Note**: For any member of `rk3FamilyTableau c₂`, $D(1)$ and $c_1 = 0$ (or direct
  evaluation) give $(b^T A)_1 = b_1 = (3 c_2 - 1) / (6 c_2)$ (`rk3FamilyTableau_vecMul_zero`),
  which vanishes precisely at the unique order-3 RKRLS method `New3` ($c_2 = 1/3$).
- **Counterexample**: `new3Tableau_vecMul_zero` (and `rk3FamilyTableau_vecMul_zero_eq_zero_iff`) in
  `Papers/arxiv_2607_06788/MethodFamilies.lean`.

#### 5. Non-Vanishing of $(b^T A)_1$ under $D(1)$ and $c_s = 1$ (§3.3, line 886; §3.4, line 941)

- **Source statement**: Section 3.3 (line 886) asserts that $D(1)$ ($b^T A = b^T - (b \cdot c)^T$)
  and $c_4 = 1$ imply $(b^T A)_1 = 0$ for every 4-stage, order-4 Runge–Kutta method; the same
  deduction is repeated in Section 3.4 (line 941) for the 6-stage, order-5 Dormand–Prince family.
- **Note**: Since $c_1 = 0$ for an explicit node-consistent tableau, the first coordinate
  of $b^T A = b^T - (b \cdot c)^T$ is $(b^T A)_1 = b_1(1 - c_1) = b_1$
  (`ButcherTableau.HasAdjointOrderOne.vecMul_zero_of_nodes_zero`), which is nonzero whenever
  $b_1 \ne 0$. (In Theorem 4 item 4, $a^T c = 1/2$ gives RKRLS order 3 without needing
  $(b^T A)_1 = 0$, and $b_1 = 0$ implies $(b^T A)_1 = 0$ under $D(1)$.)
- **Counterexample**: `classicRK4Tableau_vecMul_zero_ne_zero` (with
  `classicRK4Tableau_vecMul_zero` showing $(b^T A)_1 = 1/6 \ne 0$) in
  `Papers/arxiv_2607_06788/MethodFamilies.lean`; similarly, in §3.4, `dopri5Tableau` satisfies
  $D(1)$ with $b_1 = 35/384 \ne 0$.

#### 6. Printed Denominator of $b_3$ in the Second 4-Stage Family (§3.3, lines 907, 910)

- **Source statement**: Line 907 prints $b_3 = \frac{1 - 2 c_2}{12 c_3 (1 - c_2)(c_3 - c_2)}$, and
  line 910 prints $b_4 = \frac{3 + 6 c_2 c_3 - 4 c_2 - 4 c_3)}{12(1 - c_2)(1 - c_3)}$.
- **Note**: The factor $(1 - c_2)$ in the denominator of $b_3$ should be $(1 - c_3)$, and
  line 910 has a stray closing parenthesis in the numerator of $b_4$.
- **Counterexample**: `not_rk4Family2_printed_isOrder_two`
  (`Papers/arxiv_2607_06788/MethodFamilies.lean`) constructs the explicit, node-consistent, order-1
  tableau at $(c_2, c_3) = (1/3, 2/3)$ with the literal printed formula for $b_3$ and proves it
  fails order $2$.
- **Formalized statement**: `rk4Family2Tableau` and `rk4Family2Tableau_isOrder_four` in
  `Papers/arxiv_2607_06788/MethodFamilies.lean`.

#### 7. Defect Basis Vector in Modified $C(2)$ (§3.4, line 939)

- **Source statement**: Line 939 writes the modified $C(2)$ condition of the 6-stage
  Dormand–Prince family as $A c = c^2 / 2 - (c_2^2 / 2) e_1$, where $e_1 = (1, 0, \dots, 0)^T$.
- **Note**: Because $c_1 = 0$ while $c_2 = (2/3) c_3 \ne 0$ and $(A c)_2 = 0$, the defect
  $c_i^2 / 2 - (A c)_i$ occurs at the second stage ($e_2$, index `1` in 0-based `Fin 6`), not at
  $e_1$.
- **Formalized statement**: `dopriFamilyTableau_mulVec_nodes_apply` in
  `Papers/arxiv_2607_06788/DormandPrinceMethods.lean`.

#### 8. `New5` Order Label and 38-Digit $c_5$ Truncation (§4, lines 966, 969–971)

- **Source statement**: Line 966 describes `New5` as a method with $s = 6$, $p = 4$, $b_1 = 0$,
  and 38–40 digit decimal values for $c_3, c_4, c_5$, stating on line 974 that the associated RKRLS
  has order 5.
- **Note**:
  1. On line 966, $p = 4$ is a typographical slip for $p = 5$ (as derived in §3.4 and stated on
     line 974).
  2. Truncating $c_5$ to 38 decimal places (line 971) leaves $b_1 \ne 0$ ($|b_1| < 10^{-38}$), so
     the literal printed decimal tableau `new5PaperPrintedTableau` does not satisfy the $b_1 = 0$
     RKRLS order-5 condition and fails algebraic RKRLS order $4$.
- **Counterexample**: `new5PaperPrintedTableau_weights_zero_ne_zero`,
  `abs_new5PaperPrintedTableau_weights_zero_lt`, and
  `not_new5PaperPrintedTableau_isRKRLSOrder_four`
  (`Papers/arxiv_2607_06788/DormandPrinceMethods.lean`).
- **Formalized statement**: Defining $c_5 = \frac{3 - 5 c_3 - 5 c_4 + 10 c_3 c_4}{5 - 10 c_3 - 10 c_4 + 30 c_3 c_4}$
  exactly from §3.4 (`new5PaperExactTableau`) agrees with the printed decimal to within $10^{-39}$
  (`abs_new5PaperExactTableau_node_four_lt`) and achieves RKRLS order $5$
  (`new5PaperExactTableau_isRKRLSOrder_five`), alongside the exact rational witness
  `new5RationalTableau_isRKRLSOrder_five`.

### Routine Typographical & Formalization Notes

- **Indices and typos in §1 & §2.1**: Equations (2) and (6) (lines 129, 203)
  write $b_n f_{n,s}$ for $b_s f_{n,s}$; line 320 writes $f_{n,1} = f_{n-1,s} = h f(\dots)$ with an
  extraneous factor $h$; Definition 1 (line 372) omits the hats on
  $(\widehat{A}^{(n)}, \widehat{b}^{(n)})$; line 381 writes $y_{2,1}$ for $y_{r,1}$;
  Equation (11) (line 391) omits hats on $\widehat{A}^{(r)}, \widehat{b}^{(r)}$ in
  $e^{(r)} (b^{(r)})^T - A^{(r)}$; Equation (12) (line 411) writes $(e_s^{(r)})^T$ for
  $(e_{rs}^{(r)})^T$ (and assumes $2 \le s$ so the last stage of block $r$ is distinct from the
  first stage of block $r$).
- **Proof typos in Lemma 1 (lines 468–499)**: The proof writes $A^{(r)}$ for
  $\bar{A}^{(r)}$ (lines 468, 471, 494), $r^{\rho(\tau)-1}\Phi_{r-1}$ and $r^{\rho(\tau)}\Phi_r$
  for $(r-1)^{\rho(\tau)-1}\Phi_{r-1}$ and $r^{\rho(\tau)-1}\Phi_r$ (lines 480–482), and omits
  $(-1)^{\rho(\tau)}$ on line 499; the block-invariance lemma equates the trailing $r - 1$ blocks
  when $\rho(\tau) = 1$ and the trailing $r + 1 - \rho(\tau)$ blocks when $2 \le \rho(\tau) \le r$
  (`ButcherTableau.rkrlsPhi_block_eq`).
- **Convergence proof notes for Theorem 2 (lines 521–614)**: Line 521 writes $y_{n-p}$ once for
  $y_{n-p+1}$ and refers to an auxiliary starting state reproducing
  $(y_n, y_{n,1}) = (y(t_n), z(t_n))$ simultaneously (whereas evaluating the $(p-1)$- and $p$-step
  composed RKRLS methods from the exact back-flow state $y(t_n - (p-1)h)$ yields the $O(h^{p+1})$
  local invariant error directly on any real Banach space); lines 605–614 omit $\alpha(\tau)$ and
  write $F(\tau)(y_{n+1})$ for $F(\tau)(y_n)$ in $y_{n,1}$. For $p = 0, 1$, the formalization
  guards $p - 1$ via $r = \max 1 (p - 1)$, proving global $O(h^p)$ convergence from $(y_0, z(0))$
  for all $p$ and from $(y_0, y_0)$ unconditionally for $p \le 5$ (and all $p$ when
  $n = 0 \vee 2 \le n$).
- **Proof typos in Theorem 4 (lines 719–845)**: Line 719 cites "item 1" for item 2; line
  741 writes $+ b^T e$ for $+\frac{1}{2^3} b^T e$; line 782 writes $(b^T A)_s = 0$ for
  $(b^T A)_1 = 0$; lines 791–794 and 800 display $n = 3$ coefficients at $n = 2$; line 812 writes
  $13 / 351$ for $13 / 324$ and omits $(b^{(n)})^T (M^{(n)})^2 c^{(n)}$ (which vanishes once
  $b_1(a^T c - 1/2) = 0$); line 845 cites item 4 rather than item 3 of Lemma 3 for
  $(b^{(n)})^T A^{(n)} M^{(n)}$.
- **Standing assumptions made explicit**: Stage-count positivity ($2 \le s$ or `NeZero s`), node
  consistency $A e = c$, last node $c_s = 1$, and parameter nondegeneracy assumptions in the
  rational method families.

## Source & Attribution

- **Title**: On the order of Runge Kutta methods reusing last stage
- **Authors**: Manuel Calvo, Juan I. Montijano, and Luis Rández
- **Copyright**: Copyright © 2026 the authors (retained under the source license)
- **Source**: [arXiv:2607.06788v1](https://arxiv.org/abs/2607.06788v1) (`arXiv:2607.06788v1`, `math.NA`,
  submitted 2026-07-07, updated 2026-07-09; LaTeX source file `RK_ReusedStageV4.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is"
  basis without warranties or representations of any kind (see Section 5 of the CC BY 4.0
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2607_06788.lean`,
  `Papers/arxiv_2607_06788/*.lean`, `README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating the
  mathematical definitions, theorems, method families, and proofs of the source preprint into
  machine-checked Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Included scope**: All definitions, structural dualities, algebraic and analytic order
  theorems, Banach-space convergence proofs, and explicit method families in **Sections 1–3** of
  `RK_ReusedStageV4.tex`, together with the explicit method definitions and order assertions for
  `New2`, `New3`, `RK-3/8`, `RKClassic`, `New4`, `DOPRI54`, and `New5` in **Section 4**
  (lines 950–975).
- **Excluded scope**: Empirical floating-point numerical experiments on DETEST problems `D1`
  (two-body problem) and `A3` (lines 977–1105), log-log convergence plots (Figures 2–3),
  experimental global-error comparison tables (Tables 2–5), and concluding narrative prose in
  Section 5 (lines 1107–1125) are outside the scope of this formalization.

## Overview

For an explicit $s$-stage Runge–Kutta tableau $(A, b, c)$ with $c_s = 1$, reusing the final
stage evaluation $f_{n-1,s}$ of step $n - 1$ as the first stage $f_{n,1}$ of step $n$ reduces
the per-step cost from $s$ to $s - 1$ function evaluations (after the first step). As a one-step
method on $(y_n, y_{n,1}) \in E \times E$—where $y_{n,1}$ is the final-stage argument from step
$n - 1$—the scheme generically loses classical order because $y_{n,1}$ approximates $y(t_n)$ only
to order $1$.

Following Calvo, Montijano, and Rández, the formalization establishes:

1. **Composed and adjoint representations**: $n$ steps of an RKRLS method starting from
   $(y_0, y_0)$ match one step of size $n h$ of the perturbed $n s$-stage composed tableau
   $\widehat{A}^{(n)} = A^{(n)} + M^{(n)}$ (`ButcherTableau.rkrlsComposedTableau`), while the
   carried argument $y_{r,1}$ equals the output of the adjoint tableau $\bar{A}^{(r)}$
   (`ButcherTableau.rkrlsAdjointTableau`) evaluated at step $-r h$ from $y_r$.
2. **Adjoint coefficient invariance**: The scaled adjoint B-series coefficients
   $\varphi_r(\tau) = (-r)^{\rho(\tau)} \bar{b}^{(r)T} \Phi_r(\tau)$ satisfy
   $\varphi_{r-1}(\tau) = \varphi_r(\tau)$ for every Butcher tree $\tau$ of order
   $\rho(\tau) \le r$ (`ButcherTableau.rkrlsVarphi_sub_one_eq`), via block invariance across the
   trailing $r + 1 - \rho(\tau)$ stage blocks (`ButcherTableau.rkrlsPhi_block_eq`), together with
   closed-form expressions for all nine trees up to order $5$.
3. **Analytic local order and global convergence**: Standard composed order equivalence
   (`isAnalyticLocalOrder_composedTableau_iff`), equivalence between analytic and algebraic
   RKRLS local order (`isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder`), and $O(h^p)$ global
   convergence along `TauCeti.flowOfLipschitz` on arbitrary real Banach spaces via the truncated
   B-series invariant curve $z(t) = y(t) + O(h)$ (`ButcherTableau.rkrlsInvariantCurve`,
   `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le_of_ge`, and
   `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le`), including sharp two-step characterizations
   ($p \le 4$) and sufficient order-$5$ criteria.
4. **RKRLS method families ($s = 2, 3, 4, 6$)**: Complete parameterizations and uniqueness
   theorems for `New2` ($s = p = 2$, coinciding with explicit Heun), `New3` ($s = p = 3$),
   the two 4-stage order-4 families (showing classical `RK4` drops to RKRLS order 3 and `RK-3/8`
   drops to RKRLS order 2 while the $b_1 = 0$ subfamily `New4` preserves order 4), and the
   3-parameter 6-stage order-5 Dormand–Prince family (showing `DOPRI54` drops to RKRLS order 3
   while the $b_1 = 0$ two-parameter subfamily preserves order 5, witnessed by `New5` and exact
   rational `new5RationalTableau`).

## Module & Theorem Correspondence

General Butcher rooted trees (`ButcherTree`, `IsTreeIso`, `elemDiff`, `elemWeight`,
`treeWeight`, `IsOrder`, `HasAdjointOrderOne`, `classicRK4Tableau`) and B-series Taylor
expansions with the forward and converse fundamental order theorems (`exactBSeriesSum`,
`bSeriesStepSum`, `IsAnalyticLocalOrder`, `isAnalyticLocalOrder_iff_isOrder`) live in
`PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree` and
`PaperLib.NumericalAnalysis.TimeIntegration.ButcherSeries`.

| Source section / statement (`RK_ReusedStageV4.tex`) | Module (`Papers/arxiv_2607_06788/`) | Key Lean declarations |
|:--- |:--- |:--- |
| §1 (Eqs. (6)–(8)) | `ComposedMethods.lean` | `rkrlsStages`, `rkrlsStep`, `rkrlsStagesNonauto`, `rkrlsStepNonauto`, `rkrlsRollout`, `norm_rkrlsStep_fst_sub_le` |
| §2.1 Composed & RKRLS tableaus (Eqs. (10), (14)) | `ComposedMethods.lean` | `composedTableau`, `rkrlsPerturbMatrix`, `rkrlsComposedTableau`, `explicitStep_composedTableau_eq_iterate`, `explicitStep_rkrlsComposedTableau_eq_rkrlsRollout` |
| §2.1 Adjoint tableau (Eqs. (11)–(12)) | `ComposedMethods.lean` | `rkrlsAdjointTableau`, `isStageSolution_rkrlsAdjointTableau_explicitStages`, `rkrlsRollout_snd_eq_stageOut_rkrlsAdjointTableau`, `heunTableau_rkrls_twoStep_duality` |
| §2.1 Adjoint B-series & Table 1 (Eq. (13), Table 1) | `AdjointInvariance.lean` | `rkrlsPhi`, `rkrlsVarphi`, `IsTreeIso.rkrlsVarphi_eq`, `rkrlsVarphi_leaf` .. `rkrlsVarphi_bushy4`, `heunTableau_rkrlsVarphi_table`, `classicRK4Tableau_rkrlsVarphi_invariance` |
| §2.1 Block invariance (Lemma 1) | `AdjointInvariance.lean` | `rkrlsPhi_leaf_block_eq`, `rkrlsPhi_block_eq`, `rkrlsVarphi_sub_one_eq`, `heunTableau_rkrlsVarphi_invariance_sharp` |
| §2.1 Standard composed order, Definition 1 & Remark 1 | `AnalyticOrder.lean` | `IsAnalyticLocalOrder.composedTableau`, `isAnalyticLocalOrder_composedTableau_iff`, `IsRKRLSAnalyticLocalOrder`, `isRKRLSAnalyticLocalOrder_iff_isRKRLSOrder`, `isRKRLSAnalyticLocalOrder_{two_of_two,three_of_two_three,four_of_three_four}` |
| §2.1 Invariant curve & global convergence (Theorem 2) | `Convergence.lean` | `rkrlsInvariantCurve`, `rkrlsStep_local_invariant_error_le`, `norm_rkrlsStep_iterate_sub_invariantCurve_le`, `norm_rkrlsRollout_fst_sub_flowOfLipschitz_le{_of_ge,_of_isRKRLSOrder}`, `heunTableau_rkrls_convergence_neg`, `exists_rkrlsOrder_four_convergence_neg` |
| §2.2 Definition 1 & composed algebraic equivalences | `OrderConditions.lean` | `IsRKRLSOrder`, `isOrder_one_composedTableau_iff` .. `isOrder_five_composedTableau` |
| §2.2 Perturbation matrix lemma (Eq. (14), Lemma 3) | `OrderConditions.lean` | `vecMul_rkrlsPerturbMatrix_eq_zero`, `rkrlsPerturbMatrix_mulVec_nodes_eq_zero`, `weights_mul_composed_vecMul_rkrlsPerturbMatrix_eq_zero`, `rkrlsPerturbMatrix_mulVec_composed_nodes_eq_zero`, `exists_rkrlsPerturbMatrix_mulVec_composed_nodes_ne_zero` |
| §2.2 Order theorem (Theorem 4, Eq. (15)) | `OrderConditions.lean` | `isRKRLSOrder_one_iff` .. `isRKRLSOrder_four_iff`, `isRKRLSOrder_five_of`, `isRKRLSOrder_{two,three,four}_of_rkrlsComposed*`, `exists_rkrlsOrder_four_tableau` |
| §3.1 ($s = 2, p = 2$) & §4 `New2` | `MethodFamilies.lean` | `rk2FamilyTableau`, `eq_rk2FamilyTableau_of_isOrder_two`, `new2Tableau`, `new2Tableau_eq_heunTableau`, `new2Tableau_unique`, `not_rk2Family_printed_isOrder_two` |
| §3.2 ($s = 3, p = 3$) & §4 `New3` | `MethodFamilies.lean` | `rk3FamilyTableau`, `rk3FamilyTableau_isRKRLSOrder_three_iff`, `eq_rk3FamilyTableau_of_isOrder_three`, `new3Tableau`, `new3Tableau_vecMul_zero`, `new3Tableau_unique` |
| §3.3 ($s = 4, p = 4$) & §4 `RKClassic`, `RK-3/8`, `New4` | `MethodFamilies.lean` | `HasAdjointOrderOne.vecMul_zero_of_nodes_zero`, `classicRK4Tableau_vecMul_zero_ne_zero`, `rk4Family1Tableau`, `rk4Family2Tableau`, `rk38Tableau`, `rk4RKRLSSubfamilyTableau`, `new4Tableau`, `not_rk4Family2_printed_isOrder_two` |
| §3.4 ($s = 6, p = 5$) & §4 `DOPRI54`, `New5` | `DormandPrinceMethods.lean` | `isOrder_five_of_dopri_conditions`, `dopriFamilyTableau`, `dopriFamilyTableau_subfamily_rkrlsOrder_five`, `dopri5Tableau`, `new5RationalTableau`, `new5PaperExactTableau`, `new5PaperPrintedTableau`, `not_new5PaperPrintedTableau_isRKRLSOrder_four` |
| §§4–5 (DETEST experiments, Figures 2–3, Tables 2–5, Conclusions) | — | Out of formalization scope |

## Source Notes & Discrepancies

See `## Formalization Notes` for counterexample-verified statement discrepancies in
`RK_ReusedStageV4.tex`, together with routine typographic and formula notes resolved in the
formalized definitions and statements.
