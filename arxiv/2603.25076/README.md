# Analytical Continuation of the Prime Zeta Function (`arXiv:2603.25076v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artur Kawalec, *Analytical continuation of prime zeta function for
$\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`).

## Formalization Notes

Notes on statement discrepancies observed when formalizing Artur Kawalec,
*Analytical continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)*
(`arXiv:2603.25076v2`, compiled source
`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`).

1. **Prime-counting convention at prime integers — Eq (6) vs. Eq (7) (`L82–90`)**
   - *Discrepancy*: Line 83 defines $\pi(x) = \sum_{p \le x} 1$ for positive integers $x$, whereas
     line 88 defines $\pi(x) = \frac{1}{2}[\sum_{p < x} 1 + \sum_{p \le x} 1]$ for positive real
     $x$, describing it as averaging the two sides of the step at integers. At every prime integer
     $p$, these two formulas differ by $1/2$.
   - *Counterexample / Reconciliation (proved under standard Lean axioms)*:
     - `Papers.arxiv_2603_25076.primeCountingStd_two` (`= 1`),
       `Papers.arxiv_2603_25076.primeCountingAvg_two` (`= 1 / 2`), and
       `Papers.arxiv_2603_25076.primeCountingStd_two_ne_primeCountingAvg_two` witness the discrepancy
       at $x = 2$, while `Papers.arxiv_2603_25076.primeCountingStd_sub_primeCountingAvg_at_prime`
       shows `primeCountingStd p - primeCountingAvg p = 1 / 2` for every prime $p$.
     - Both functions induce identical remainder integrals
       (`Papers.arxiv_2603_25076.integral_Ioc_cpow_neg_sub_one_mul_avg_eq`, since they agree away
       from primes and differ by at most $1/2$ by
       `Papers.arxiv_2603_25076.abs_primeCountingAvg_sub_primeCountingStd_le`), and both satisfy the
       same Eq (11) and Eq (14) error bounds (`isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh`,
       `isBigO_boundary_avg_of_rh`).

2. **Critical-strip divergence of Eq (13) in the Eq (12) Stieltjes derivation (`L111–127`)**
   - *Discrepancy*: The improper integral derivation of Eq (12) on lines 113–117 splits
     $\int_x^\infty t^{-s}\,d\pi(t)$ into $\int_x^\infty \frac{dt}{t^s \log t} + \int_x^\infty t^{-s}\,df(t)$
     and evaluates $\int_x^\infty \frac{dt}{t^s \log t} = E_1((s-1)\log x)$ via Eq (13) for
     $\mathrm{Re}(s) > \frac{1}{2}$. When $\mathrm{Re}(s) \le 1$, however, the improper integral
     $\int_x^\infty \frac{dt}{t^s \log t}$ diverges.
   - *Counterexample / Repair (proved under standard Lean axioms)*:
     - `Papers.arxiv_2603_25076.not_tendsto_integral_cpow_neg_div_log_three_quarters` proves that
       for every real $x \ge 2$, the truncated integrals $\int_x^y t^{-3/4}(\log t)^{-1}\,dt$ do not
       converge to any finite limit $L \in \mathbb{C}$ as $y \to \infty$ (their norms tend to $+\infty$).
     - The identity $\int_x^\infty t^{-s}(\log t)^{-1}\,dt = E_1((s-1)\log x)$ holds on its
       genuine convergence half-plane $\mathrm{Re}(s) > 1$
       (`Papers.arxiv_2603_25076.integral_Ioi_cpow_neg_div_log_eq_expIntegralE1`). For all
       $s \in \mathbb{C} \setminus \{1\}$ and $2 \le x \le y$, the formalization first establishes the
       exact finite-interval Abel/Stieltjes remainder identity
       `Papers.arxiv_2603_25076.finite_interval_abel_pvLogIntegral_eq` using
       `Papers.arxiv_2603_25076.integral_cpow_neg_div_log_eq_sub_expIntegralE1`, and then passes to
       the $y \to \infty$ limit under RH via
       `Papers.arxiv_2603_25076.primeZetaContAt_eq_primeZetaCont_of_rh`.

3. **Complex exponent in Big-$O$ notation — Eq (12) & Eq (14) (`L118, L130–132`)**
   - *Discrepancy*: Lines 118 and 131 write $O(x^{\frac{1}{2}-s}\log x)$ with complex $s$ inside
     the real order symbol $O(\cdot)$. Because $|x^{\frac{1}{2}-s}| = x^{\frac{1}{2}-\mathrm{Re}(s)}$
     for $x > 0$, the intended asymptotic bounding function is $x^{\frac{1}{2}-\mathrm{Re}(s)} \log x$.
   - *Formalization*: `Papers.arxiv_2603_25076.isBigO_remainder_integral_of_rh`,
     `Papers.arxiv_2603_25076.isBigO_boundary_std_of_rh`,
     `Papers.arxiv_2603_25076.isBigO_boundary_avg_of_rh`, and
     `Papers.arxiv_2603_25076.isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh` state the
     exact asymptotic rate `fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x`.

4. **Minor typographical notes (`L115`, `L138`, equation labels)**
   - Line 115 writes $d\operatorname{li}(x)$ for the integration variable $d\operatorname{li}(t)$,
     line 138 writes `"introduce at branch cut"` for `"introduce a branch cut"`, and displayed
     equations reuse the same equation label throughout the source TeX.

## Source & Attribution

- **Title**: *Analytical continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)*
- **Author(s)**: Artur Kawalec
- **Copyright**: Copyright © 2026 Artur Kawalec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25076v2 (`arXiv:2603.25076v2`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes all mathematical definitions, intermediate Abel/Stieltjes summation
steps, von Koch conditional prime-counting bounds, convergence rates, analyticity, branch-cut
discontinuity, pole singularity at $s = 1$, and exponential zeta identities from Sections 1–3 of the
preprint:

- **Conditional companions and headline theorems**:
  `PaperLib.NumberTheory.RiemannHypothesis.VonKoch` (in `PaperLib`) and the modules
  `PrimeZetaMobius.lean`, `ExpIntegralAndCounting.lean`, `StieltjesRemainder.lean`,
  `AnalyticContinuation.lean`, and `BranchCutAndZetaIdentity.lean` take
  `(hRH : RiemannHypothesis)` explicitly where the Riemann Hypothesis is invoked (in particular,
  `Papers.arxiv_2603_25076.exists_primeZeta_asymptotic_of_rh` extends
  `PaperLib.Complex.exists_primeZeta_asymptotic_of_one_lt_re` to $\mathrm{Re}(s) > \frac{1}{2}$,
  $s \ne 1$ under `RiemannHypothesis`), while `MainTheorem.lean` derives the
  corresponding headline theorems from the `_of_rh` companions; see
  [Conditional Axiom Dependencies (RH / GRH)](#conditional-axiom-dependencies-rh--grh).
- **Section 1 background remarks and Section 3 numerical plots**: Section 1's citations of
  Fröberg [2] (Möbius continuation to $\mathrm{Re}(s) > 0$) and Titchmarsh [5, p. 215] (natural
  boundary at $\mathrm{Re}(s) = 0$) are background literature remarks rather than theorems proved in
  this paper; Eq (2) is proved unconditionally for $\mathrm{Re}(s) > 1$ in `PrimeZetaMobius.lean`,
  and $\exp(P_{\mathrm{cont}}(s) + T(s)) = \zeta(s)$ is proved on $\mathrm{Re}(s) > \frac{1}{2}$,
  $s \ne 1$ in `BranchCutAndZetaIdentity.lean`. Section 3's Pari/GP script and empirical `ploth`
  plots (Figs. 1–3) are computational illustrations; the mathematical justification for evaluating
  $\mathrm{Re}[P(s)]$ along the branch cut $(\frac{1}{2}, 1)$ is formalized via
  `primeZetaCont_im_eq_neg_pi_of_mem_Ioo` and
  `re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta`.

## Conditional Axiom Dependencies (RH / GRH)

The following headline declarations in `Papers.arxiv_2603_25076` (`MainTheorem.lean`) apply the
`PaperLib` Riemann Hypothesis megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`) to
their conditional `_of_rh` counterparts proved under standard Lean axioms:

- `Papers.arxiv_2603_25076.differentiableOn_primeZetaCont` (from `Papers.arxiv_2603_25076.differentiableOn_primeZetaCont_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.eqOn_primeZetaCont` (from `Papers.arxiv_2603_25076.eqOn_primeZetaCont_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_primeZetaCont_sub_partial_add_expIntegralE1` (from `Papers.arxiv_2603_25076.isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh` via `RH`) — Theorem 1 / Eq (3) & Eq (12) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_primeZetaCont` (from `Papers.arxiv_2603_25076.tendsto_primeZetaCont_of_rh` via `RH`) — Theorem 1 / Eq (3) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_primeZetaCont_three_quarters_add_I` (from `Papers.arxiv_2603_25076.tendsto_primeZetaCont_of_rh` via `RH`) — Theorem 1 / Eq (3) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_primeCountingStd_sub_pvLogIntegral` (from `Papers.arxiv_2603_25076.isBigO_primeCountingStd_sub_pvLogIntegral_of_rh` via `RH`) — Theorem 1 / Equation (11) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_primeCountingAvg_sub_pvLogIntegral` (from `Papers.arxiv_2603_25076.isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh` via `RH`) — Theorem 1 / Equation (11) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.integrableOn_Ioi_remainder` (from `Papers.arxiv_2603_25076.integrableOn_Ioi_remainder_of_rh` via `RH`) — Theorem 1 / Equation (12) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.primeZetaContAt_eq_primeZetaCont` (from `Papers.arxiv_2603_25076.primeZetaContAt_eq_primeZetaCont_of_rh` via `RH`) — Theorem 1 / Equation (12) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_remainder_integral` (from `Papers.arxiv_2603_25076.isBigO_remainder_integral_of_rh` via `RH`) — Theorem 1 / Equation (12) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_boundary_std` (from `Papers.arxiv_2603_25076.isBigO_boundary_std_of_rh` via `RH`) — Theorem 1 / Equation (14) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.isBigO_boundary_avg` (from `Papers.arxiv_2603_25076.isBigO_boundary_avg_of_rh` via `RH`) — Theorem 1 / Equation (14) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_primeZetaCont_with_boundary` (from `Papers.arxiv_2603_25076.tendsto_primeZetaCont_with_boundary_of_rh` via `RH`) — Theorem 1 / Equation (15) (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:108`): `"assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsGT_zero` (from `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsGT_zero_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsLT_zero` (from `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsLT_zero_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.primeZetaCont_branchCut_jump` (from `Papers.arxiv_2603_25076.primeZetaCont_branchCut_jump_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.not_continuousAt_primeZetaCont_of_mem_Ioo` (from `Papers.arxiv_2603_25076.not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.tendsto_norm_primeZetaCont_nhdsNE_one` (from `Papers.arxiv_2603_25076.tendsto_norm_primeZetaCont_nhdsNE_one_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.not_tendsto_primeZetaCont_nhdsNE_one` (from `Papers.arxiv_2603_25076.not_tendsto_primeZetaCont_nhdsNE_one_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane` (from `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum` (from `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`
- `Papers.arxiv_2603_25076.re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta` (from `Papers.arxiv_2603_25076.re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh` via `RH`) — Theorem 1 (`prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex:58`): `"which is analytic for $\Re(s)>\tfrac{1}{2}$ with a branch cut on $(\tfrac{1}{2},1]$ assuming (RH)."`

## Module Map

- `Papers/arxiv_2603_25076/PrimeZetaMobius.lean` — Eq (1) absolute convergence (`Re(s) > 1`) and
  Eq (2) Möbius inversion formula via Euler-product and principal logarithms.
- `Papers/arxiv_2603_25076/ExpIntegralAndCounting.lean` — Eq (4)–(10) exponential/logarithmic
  integrals, `primeCountingStd` vs `primeCountingAvg` discrepancy, and Eq (13) with critical-strip
  divergence witness at $s = 3/4$.
- `Papers/arxiv_2603_25076/StieltjesRemainder.lean` — Finite-interval Abel/Stieltjes summation
  identity for all $s \ne 1$, a.e. invariance under step-averaging, and Eq (12) on `Re(s) > 1`.
- `Papers/arxiv_2603_25076/AnalyticContinuation.lean` — Conditional continuation `primeZetaCont`
  on `slitHalfPlane`, cutoff independence, holomorphicity, uniqueness, Eq (11)/(14)/(15)
  asymptotic bounds, and Theorem 1 / Eq (3) taking `(hRH : RiemannHypothesis)` explicitly (using
  `PaperLib.NumberTheory.RiemannHypothesis.VonKoch`).
- `Papers/arxiv_2603_25076/BranchCutAndZetaIdentity.lean` — Holomorphicity of
  `PaperLib.Complex.primeZeta` and `PaperLib.Complex.primeZetaHigherPowerSum`, $2\pi i$ branch-cut
  jump across $(\frac{1}{2}, 1)$, pole singularity at $s = 1$,
  $\exp(P_{\mathrm{cont}}(s) + T(s)) = \zeta(s)$, and `exists_primeZeta_asymptotic_of_rh` (proved
  under standard Lean axioms).
- `Papers/arxiv_2603_25076/MainTheorem.lean` — Unconditionalized headline theorems (applying
  `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) and concrete domain/branch-cut sanity checks.

## Verification

```bash
lake build
lake exe axioms --root Papers
lake exe runLinter --no-build
```
