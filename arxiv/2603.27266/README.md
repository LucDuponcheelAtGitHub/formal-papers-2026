# `Papers/arxiv_2603_27266`: Multiple Zeta Functions and Their Variants at Identical Arguments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`Overleaf_MZF_identical_agrgument.tex`).

## Formalization Notes

Statement and typographical discrepancies identified in
`Overleaf_MZF_identical_agrgument.tex` (Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*, `arXiv:2603.27266`).

---

### Note 1 — Missing factor `3` on `\zeta(s)\zeta(2s)` in Equation (7)

1. **Source location**: `Overleaf_MZF_identical_agrgument.tex`,
   Section 1, line 168, Equation (7):
   $$\zeta_3(s) = \frac{1}{6}\left\{\zeta(s)^3 - \zeta(s)\zeta(2s) + 2\zeta(3s)\right\}.$$
2. **Mathematical explanation & counterexample**: From the recurrence (5)
   and the complete Bell polynomial $Y_3(x_1,x_2,x_3) = x_1^3 + 3x_1x_2 + x_3$ (stated correctly
   in Remark 3, line 390, and reflected in Equation (8),
   line 172), substituting $x_m = -(m-1)!\,\zeta(ms)$ yields $-3\,\zeta(s)\zeta(2s)$, not
   $-\zeta(s)\zeta(2s)$. At $s = 2$, using $\zeta(2) = \pi^2/6$, $\zeta(4) = \pi^4/90$, and
   $\zeta(6) = \pi^6/945$, the true value is
   $$\zeta_3(2) = \frac{\pi^6}{5040},$$
   whereas the printed right-hand side evaluates to
   $$\frac{1}{6}\left(\frac{\pi^6}{216} - \frac{\pi^6}{540} + \frac{2\pi^6}{945}\right) = \frac{37\pi^6}{45360} \neq \frac{\pi^6}{5040}.$$
3. **Compiling Lean disproof (`Papers/arxiv_2603_27266/Errata.lean`)**:
   - [`Papers.arxiv_2603_27266.erratum_mzfSeries_const_three_ne_at_two`](Papers/arxiv_2603_27266/Errata.lean) (counterexample at $s = 2$)
   - [`Papers.arxiv_2603_27266.erratum_mzfSeries_const_three_formula_false`](Papers/arxiv_2603_27266/Errata.lean) (refutation of the universally quantified formula for $s > 1$)
4. **Amended Lean theorem (`Papers/arxiv_2603_27266/BellIdentities.lean`)**:
   - [`Papers.arxiv_2603_27266.mzfDiag_three`](Papers/arxiv_2603_27266/BellIdentities.lean) (meromorphic identity on $\mathbb{C}$)
   - [`Papers.arxiv_2603_27266.mzfSeries_const_three`](Papers/arxiv_2603_27266/BellIdentities.lean) (convergent series for $1 < \Re(s)$)

---

### Note 2 — Subscript `r` instead of `j` in Theorem 3

1. **Source location**: `Overleaf_MZF_identical_agrgument.tex`,
   Section 1, Theorem 3, line 219:
   $$t_r^\star(s) = \sum_{j=0}^{r}\frac{(-1)^{r-j}}{2^{(r-j)s}}\zeta_{r-j}(s)\zeta_r^\star(s).$$
2. **Mathematical explanation & counterexample**: Using $t(ms) = (1 - 2^{-ms})\zeta(ms)$ and the
   binomial convolution identity (17) (line 334), the star factor inside the
   summation carries the index $j$, i.e. $\zeta_j^\star(s)$, rather than the fixed outer depth $r$.
   Taking $r = 1$ and $s = 2$ (satisfying all original hypotheses $r \ge 1, s > 1$), the true LHS is
   $$t_1^\star(2) = t(2) = \left(1 - 2^{-2}\right)\zeta(2) = \frac{3}{4}\cdot\frac{\pi^2}{6} = \frac{\pi^2}{8},$$
   whereas the printed RHS is
   $$\left(-2^{-2}\zeta_1(2) + \zeta_0(2)\right)\zeta_1^\star(2) = \left(1 - \frac{\pi^2}{24}\right)\frac{\pi^2}{6} = \frac{\pi^2}{6} - \frac{\pi^4}{144}.$$
   Equating them forces $\pi^2 = 6$, contradicting $\pi > 3$ ($\pi^2 > 9$).
3. **Compiling Lean disproof (`Papers/arxiv_2603_27266/Errata.lean`)**:
   - [`Papers.arxiv_2603_27266.erratum_mtsfSeries_const_one_two_ne`](Papers/arxiv_2603_27266/Errata.lean) (counterexample at $r = 1, s = 2$)
   - [`Papers.arxiv_2603_27266.erratum_mtsfSeries_const_formula_false`](Papers/arxiv_2603_27266/Errata.lean) (refutation of the universally quantified formula for $r \ge 1, s > 1$)
4. **Amended Lean theorem (`Papers/arxiv_2603_27266/BellIdentities.lean`)**:
   - [`Papers.arxiv_2603_27266.mtsfDiag_eq_sum`](Papers/arxiv_2603_27266/BellIdentities.lean) (for all $r \in \mathbb{N}$ and $s \in \mathbb{C}$)
   - [`Papers.arxiv_2603_27266.mtsfSeries_const_eq_sum_mzfSeries_mul_mzsfSeries`](Papers/arxiv_2603_27266/BellIdentities.lean) (convergent series for $1 < \Re(s)$)

---

### Note 3 — Missing depth factor `r` in `\mathbb{Q}^\ast \pi^{2k}`

1. **Source location**: `Overleaf_MZF_identical_agrgument.tex`,
   Section 1 line 246 and Section 4 line 475:
   $$\zeta_r(2k),\, t_r(2k),\, \zeta_r^\star(2k),\, t_r^\star(2k) \in \mathbb{Q}^\ast \pi^{2k} \qquad (k \ge 1).$$
   (Contrast lines 484–488, which correctly carry $(2\pi)^{2rk}$.)
2. **Mathematical explanation & counterexample**: By weight homogeneity (15) (line 325)
   of $Y_r$ applied to $\zeta(2jk) \in \mathbb{Q}^\ast \pi^{2jk}$, every partition summand has
   $\pi$-exponent $\sum_{j=1}^r 2jk\,c_j = 2rk$. At $r = 2, k = 1$ ($s = 2$):
   $$\zeta_2(2) = \frac{\pi^4}{120},\qquad \zeta_2^\star(2) = \frac{7\pi^4}{360},\qquad t_2(2) = \frac{\pi^4}{384},\qquad t_2^\star(2) = \frac{5\pi^4}{384}.$$
   If any of $c\pi^4$ ($c \in \mathbb{Q}^\times$) belonged to $\mathbb{Q}\cdot\pi^2$, then $\pi^2$
   would be rational, contradicting Hermite–Lindemann transcendence of $\pi$
   (`Real.transcendental_rat_pi`, hence `irrational_pi_sq`).
3. **Compiling Lean disproof (`Papers/arxiv_2603_27266/Errata.lean`)**:
   - [`Papers.arxiv_2603_27266.irrational_pi_sq`](Papers/arxiv_2603_27266/Errata.lean)
   - [`Papers.arxiv_2603_27266.erratum_mzfDiag_two_not_mem_rat_mul_pi_sq`](Papers/arxiv_2603_27266/Errata.lean),
     [`Papers.arxiv_2603_27266.erratum_mzsfDiag_two_not_mem_rat_mul_pi_sq`](Papers/arxiv_2603_27266/Errata.lean),
     [`Papers.arxiv_2603_27266.erratum_mtfDiag_two_not_mem_rat_mul_pi_sq`](Papers/arxiv_2603_27266/Errata.lean),
     [`Papers.arxiv_2603_27266.erratum_mtsfDiag_two_not_mem_rat_mul_pi_sq`](Papers/arxiv_2603_27266/Errata.lean)
     (plus `erratum_*Series_const_two_not_mem_rat_mul_pi_sq` and universal `erratum_*Diag_two_mul_nat_rat_pi_sq_false`)
4. **Amended Lean theorem (`Papers/arxiv_2603_27266/SpecialValues.lean`)**:
   - [`Papers.arxiv_2603_27266.exists_rat_ne_zero_mzfDiag_two_mul_nat`](Papers/arxiv_2603_27266/SpecialValues.lean),
     [`Papers.arxiv_2603_27266.exists_rat_ne_zero_mzsfDiag_two_mul_nat`](Papers/arxiv_2603_27266/SpecialValues.lean),
     [`Papers.arxiv_2603_27266.exists_rat_ne_zero_mtfDiag_two_mul_nat`](Papers/arxiv_2603_27266/SpecialValues.lean),
     [`Papers.arxiv_2603_27266.exists_rat_ne_zero_mtsfDiag_two_mul_nat`](Papers/arxiv_2603_27266/SpecialValues.lean)
     (and `exists_rat_ne_zero_*Series_const_two_mul_nat`, establishing membership in $\mathbb{Q}^\times \pi^{2rk}$)

---

### Note 4 — Index mismatch `(-1)^n E_{2n}` and Eulerian-number confusion in Equation (4)

1. **Source location**: `Overleaf_MZF_identical_agrgument.tex`,
   Section 1, lines 118–120, Equation (4):
   $$t_r^\star(2) = t_r^\star(2,\dots,2) = \frac{\pi^{2r}}{2^{2r}(2r)!}(-1)^n E_{2n}, \quad \text{where } E_n \text{ is the } n\text{-th Eulerian number}.$$
2. **Mathematical explanation & counterexample**:
   - **Index mismatch**: The sign and subscript use an unbound index $n$ instead of the depth $r$
     (the true expression is $(-1)^r E_{2r}$). Even with classical Euler numbers (`eulerNumber`),
     taking $r = 2, n = 1$ gives $\frac{\pi^4}{384}(-1)^1 E_2 = \frac{\pi^4}{384} \neq \frac{5\pi^4}{384} = t_2^\star(2)$.
   - **Euler vs. Eulerian numbers**: The sequence $E_n$ occurring here is the **classical Euler number**
     (`eulerNumber n`, defined by $\mathrm{sech}\, x = \sum_{n \ge 0} E_n \frac{x^n}{n!}$, with
     $E_0 = 1, E_2 = -1, E_4 = 5, \dots$), **not** the **Eulerian number** $E(m, k)$
     (`Nat.eulerianNumber m k`, counting permutations in $\mathfrak{S}_m$ with $k$ descents/excedances).
     At $r = 2$, $t_2^\star(2) = \frac{\pi^4}{2^4\cdot 4!}\cdot 5$, whereas $(-1)^n E(m, k) \neq 5$ for
     **all** $n, m, k \in \mathbb{N}$ (and in particular $(-1)^n E(2n, k) \neq 5$ for all $n, k \in \mathbb{N}$),
     because $E(m, k) \le 4$ for $m < 4$, $E(m, 0) = E(m, m-1) = 1$, $E(m, k) = 0$ for $k \ge m$, and
     $E(m, k) \ge 11$ whenever $m \ge 4$ and $1 \le k \le m - 2$.
3. **Compiling Lean disproof (`Papers/arxiv_2603_27266/Errata.lean`)**:
   - [`Papers.arxiv_2603_27266.erratum_mtsfDiag_two_index_mismatch`](Papers/arxiv_2603_27266/Errata.lean)
   - [`Papers.arxiv_2603_27266.erratum_mtsfDiag_two_ne_eulerianNumber`](Papers/arxiv_2603_27266/Errata.lean)
   - [`Papers.arxiv_2603_27266.erratum_mtsfDiag_two_ne_any_eulerianNumber`](Papers/arxiv_2603_27266/Errata.lean)
   - [`Papers.arxiv_2603_27266.erratum_mtsfSeries_const_two_ne_eulerianNumber`](Papers/arxiv_2603_27266/Errata.lean)
4. **Amended Lean theorem (`Papers/arxiv_2603_27266/TwoValues.lean`)**:
   - [`Papers.arxiv_2603_27266.mtsfDiag_two_eval`](Papers/arxiv_2603_27266/TwoValues.lean)
   - [`Papers.arxiv_2603_27266.mtsfSeries_const_two_eval`](Papers/arxiv_2603_27266/TwoValues.lean)

---

### Minor Proof-Prose Typos and Domain-Boundary Notes

- **Line 361 (proof of Theorem 1)**: writes `=-g(x)\sum_{i\geq 1}b_ix^{i-1}` with `g(x)`
  instead of `p(x)` (defined on line 349).
- **Line 431 (proof of Theorem 3)**: inside the factor $Y_{r-j}(\dots)$, the
  last argument is printed as `(r-j-1)!\zeta(js)` instead of `(r-j-1)!\zeta((r-j)s)`.
- **Line 195 vs. lines 449–454**: line 195 states the leading asymptotic
  $\zeta_r(s) \sim \frac{(-1)^{(k+1)l}}{k^l l!}\zeta_m(1/k)\,(sk-1)^{-l}$ as $s \to 1/k$, and line
  449 defines $R(k;\zeta_r)$ as the coefficient of $(ks-1)^{-l}$ (rather than the centered Laurent
  coefficient of $(s - 1/k)^{-l}$, which scales by $k^{-l}$ to $\frac{(-1)^{(k+1)l}}{k^{2l}l!}\zeta_m(1/k)$).
  Note also that when $k \mid r$ ($m = 0$), line 453 relies on the empty-product convention
  $\zeta_0(1/k) = 1$. Both forms are formalized in `Singularities.lean`
  (`tendsto_sub_mul_pow_mzfDiag`, `tendsto_sub_pow_mul_mzfDiag`, `mzfDiag_isEquivalent_inv_natCast`).
- **Lines 571–575 (Corollary 1 / Equation (25))**: the corollary is stated for
  $r \ge 1$. Note that $\zeta_r(0) = \frac{(-1)^r}{4^r}\binom{2r}{r}$ also holds at $r = 0$
  (`mzfDiag_zero_eval`), whereas the star formula
  $\zeta_r^\star(0) = -\frac{1}{r\,2^{2r-1}}\binom{2r-2}{r-1}$ genuinely requires the $r \ge 1$
  guard (`mzsfDiag_zero_eval`), since $\zeta_0^\star(0) = 1$.

## Source & Attribution

- **Title**: *A note on the multiple zeta functions and their variants at identical arguments*
- **Author(s)**: Pawan Singh Mehta
- **Copyright**: Copyright © 2026 Pawan Singh Mehta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27266 (`arXiv:2603.27266v1`); DOI: https://doi.org/10.1007/s44007-026-00253-6; *La Matematica*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Prerequisites

All compiled definitions, propositions, theorems, remarks, and corollaries (Sections 1–4,
`lines 80–621`, zero figures) are formalized from `Mathlib`, `TauCeti`, and the following
`PaperLib` carriers:

- `PaperLib.NumberTheory.MultipleZeta.Basic`
- `PaperLib.Combinatorics.Enumerative.BellPartition`
- `PaperLib.Combinatorics.Enumerative.BellPolynomial`
- `PaperLib.Combinatorics.Enumerative.Stirling`
- `PaperLib.Combinatorics.Enumerative.CentralBinomial`
- `PaperLib.Combinatorics.Derangements.Excedance`
- `PaperLib.Analysis.Complex.IsolatedSingularity`
- `PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial`
- `PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating`
- `PaperLib.NumberTheory.SiegelShidlovsky.Defs`

## Module Overview

- **[`Papers.arxiv_2603_27266.Series`](Papers/arxiv_2603_27266/Series.lean)**:
  Open convergence domain $U_r \subset \mathbb{C}^r$ (`mzfDomain`), depth-$1$ multiple $t$-function
  `mtfFun`, multivariate series `mzfSeries`, `mzsfSeries`, `mtfSeries`, `mtsfSeries`, and
  depth-$0$ / depth-$1$ evaluations.
- **[`Papers.arxiv_2603_27266.Summability`](Papers/arxiv_2603_27266/Summability.lean)**:
  Unconditional absolute summability on $U_r$, agreement with `MultipleZeta.multipleZeta` and
  `MultipleZeta.multipleZetaStar`, and depth-$2$ harmonic/stuffle identities.
- **[`Papers.arxiv_2603_27266.NewtonRecurrences`](Papers/arxiv_2603_27266/NewtonRecurrences.lean)**:
  Newton's identity (`natCast_mul_hsymm_eq_sum`), symmetric polynomial partial-sum limits, and the
  fundamental recursive formulas.
- **[`Papers.arxiv_2603_27266.BellPolynomials`](Papers/arxiv_2603_27266/BellPolynomials.lean)**:
  Section 2–3 recursive definitions `expPartialBellPoly` and `expCompleteBellPoly`, exponential
  generating functions, bridge to `ordBellPoly`, and closed-form Newton recurrence solvers.
- **[`Papers.arxiv_2603_27266.BellProperties`](Papers/arxiv_2603_27266/BellProperties.lean)**:
  Additive convolution, homogeneity, partition
  expansions over `Combinatorics.bellPartitions` and `Combinatorics.weightPartitions`, and Stirling/Pochhammer evaluations.
- **[`Papers.arxiv_2603_27266.BellIdentities`](Papers/arxiv_2603_27266/BellIdentities.lean)**:
  Univariate continuations `mzfDiag`, `mzsfDiag`, `mtfDiag`, `mtsfDiag`, partition-sum expansions, agreement with Section 1 series on $1 < \Re(s)$,
  repaired functional relations, and explicit depth-$2$ and repaired
  depth-$3$ formulas (Equations (7) and (8)).
- **[`Papers.arxiv_2603_27266.AnalyticStructure`](Papers/arxiv_2603_27266/AnalyticStructure.lean)**:
  Regular locus `mzfDiagRegularSet` ($\mathbb{C} \setminus \{1/k : 1 \le k \le r\}$),
  connectedness, complex analyticity, global meromorphicity, uniqueness of continuation,
  removability, conjugation symmetry, reality, and nonvanishing $(-1)^m \Re\,\zeta_m(1/k) > 0$.
- **[`Papers.arxiv_2603_27266.Singularities`](Papers/arxiv_2603_27266/Singularities.lean)**:
  Complete singularity classification: exact pole order $\lfloor r/k \rfloor$
  at $s = 1/k$, complex and real leading Laurent asymptotics, and a concrete depth-$3$ simple-pole
  witness at $s = 1/2$.
- **[`Papers.arxiv_2603_27266.JiuShiSeries`](Papers/arxiv_2603_27266/JiuShiSeries.lean)**:
  Formal power-series proofs of the Jiu–Shi Bell–Bernoulli identities and
  Merca's partition-sum formulas for $\zeta(2k)$.
- **[`Papers.arxiv_2603_27266.TwoValues`](Papers/arxiv_2603_27266/TwoValues.lean)**:
  Closed-form evaluations of $\zeta_r(2)$, $\zeta_r^\star(2)$, $t_r(2)$, and repaired
  $t_r^\star(2)$ (Equation (3), repaired Equation (4)).
- **[`Papers.arxiv_2603_27266.SpecialValues`](Papers/arxiv_2603_27266/SpecialValues.lean)**:
  Trivial zeros at negative even integers $-2k$, complete Bell–Bernoulli formulas and repaired
  $\mathbb{Q}^\times \pi^{2rk}$ rationality at $2k$, special values and nonvanishing at $s = 0$, and sharp $r \to \infty$ asymptotics.
- **[`Papers.arxiv_2603_27266.Errata`](Papers/arxiv_2603_27266/Errata.lean)**:
  Compiling Lean counterexamples and universal refutations for four source discrepancies, plus
  `joint_domain_nonvacuity_witnesses`.
- **[`Papers.arxiv_2603_27266`](Papers/arxiv_2603_27266/)**:
  Umbrella module publicly exporting all twelve submodules above.

## Verification Commands

Run from the repository root:

```bash
lake build --no-ansi -q PaperLib.Combinatorics.Enumerative.BellPartition 'Papers.arxiv_2603_27266'
lake exe runLinter --no-build PaperLib.Combinatorics.Enumerative.BellPartition 'Papers.arxiv_2603_27266'
lake exe module-system PaperLib.Combinatorics.Enumerative.BellPartition 'Papers.arxiv_2603_27266'
lake exe axioms --module PaperLib.Combinatorics.Enumerative.BellPartition 'Papers.arxiv_2603_27266'
```
