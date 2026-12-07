# A Sharp Logarithmic Condition for the Hardy Operator on $L^1(0,\infty)$ and $\ell^1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah**,
*A sharp logarithmic condition for the Hardy operator on $L^{1}(0,\infty)$ and $\ell^1$*,
`arXiv:2603.21252v1` (submitted 2026-03-22).

## Formalization Notes

This document records three statement discrepancies encountered while formalizing the compiled
LaTeX source `OST-arXiv.tex` of Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah,
*A sharp logarithmic condition for the Hardy operator on $L^{1}(0,\infty)$ and $\ell^1$*
(`arXiv:2603.21252v1`, submitted 2026-03-22). All qualitative characterizations and main theorems
of the preprint (`\label{prop:necessary}`, and `\label{thm:main2}`) hold exactly as stated; the notes below concern
only implicit constant dependencies and homogeneous norm lower bounds in the cited local theorem
and quantitative corollaries.

---

### 1. Endpoint-Dependent Implicit Constants in Theorem 1.1

- **Compiled source location (`arXiv:2603.21252v1`)**: `OST-arXiv.tex`, Section 1, Theorem 1.1
  (`\label{thm:HL}`, lines 141–148, citing Hardy–Littlewood `[HL1930, Theorem 11]`), read alongside
  the global notation convention on line 214 (*"Throughout this text, for two positive quantities
  $A$ and $B$, the notation $A\lesssim B$ (resp. $A\gtrsim B$) means that $A\le CB$ ($A\ge CB$)
  for some universal constant $C>0$"*).
- **Mathematical note**: In Hardy and Littlewood's local theorem on $(0, a)$ (`a > 0`), the
  multiplicative constants in both parts (i) and (ii) depend on the interval length $a > 0$ (and
  are universal when $a = 1$, the normalized interval in `[HL1930]`). A single universal constant
  $C > 0$ independent of $a > 0$ cannot satisfy either inequality across all $a \in (0, \infty)$,
  even restricting to pairs where both quantities $A$ and $B$ are strictly positive:
  1. **Part (i)**: For the positive constant function $f(x) = \frac{1}{2}$ on $(0, \infty)$, one
     has $\log^+ f(x) = 0$, so $1 + \int_0^a f(x)\log^+ f(x)\,\mathrm{d}x = 1 > 0$ and the
     right-hand side equals $C(1 + 0) = C$, whereas $\mathcal{Q}f(x) = \frac{1}{2}$ gives
     $\int_0^a \mathcal{Q}f(x)\,\mathrm{d}x = \frac{a}{2} > C$ for $a = 2C + 2$.
  2. **Part (ii)**: For the strictly positive, smooth, strictly decreasing family
     $f_a(x) = a^{-1} e^{-x}$ on $(0, \infty)$ ($0 < a < e^{-2}$), one has
     $K := \int_0^a \mathcal{Q}f_a(x)\,\mathrm{d}x \le 1$, so $1 + K\log^+ K = 1 > 0$, while
     $\int_0^a f_a(x)\log^+ f_a(x)\,\mathrm{d}x \ge \frac{\ln(1 / a) - 1}{e} \to +\infty$ as
     $a \to 0^+$.
- **Lean counterexamples** (`Papers/arxiv_2603_21252/HardyLittlewoodLocal.lean`):
  - `Papers.arxiv_2603_21252.not_exists_uniform_const_hardyAvgOp_Ioo_le_posLog`
  - `Papers.arxiv_2603_21252.not_exists_uniform_const_posLog_le_hardyAvgOp_Ioo`
- **Amended statements** (`Papers/arxiv_2603_21252/HardyLittlewoodLocal.lean`): Allowing $C > 0$
  to depend only on the fixed endpoint $a > 0$ restores both parts (i) and (ii) for all positive
  (and nonnegative) measurable functions on $(0, \infty)$, with universal constants at $a = 1$:
  - `Papers.arxiv_2603_21252.exists_const_integral_hardyAvgOp_Ioo_le_posLog` and
    `Papers.arxiv_2603_21252.exists_const_integral_hardyAvgOp_Ioo_le_posLog_of_pos` (plus
    `Papers.arxiv_2603_21252.integral_hardyAvgOp_Ioo_unit_le_posLog` at $a = 1$)
  - `Papers.arxiv_2603_21252.exists_const_integral_mul_posLog_Ioo_le`,
    `Papers.arxiv_2603_21252.exists_const_integral_mul_posLog_Ioo_le_of_pos`, and
    `Papers.arxiv_2603_21252.exists_const_integral_mul_posLog_Ioo_le_of_integrableOn` (plus
    `Papers.arxiv_2603_21252.integral_mul_posLog_Ioo_unit_le` at $a = 1$)

---

### 2. Homogeneous Norm Lower Bound in Corollary 2.4 (`\label{cor:main1}`, `\eqref{eq:equivnorm}`)

- **Compiled source location (`arXiv:2603.21252v1`)**: `OST-arXiv.tex`, Section 2, Corollary 2.4
  (`\label{cor:main1}`, equation `\eqref{eq:equivnorm}`, lines 363–367; see also the introductory
  summary on lines 160–161).
- **Mathematical note**: For nonnegative $f \in L^1(0, \infty)$, the qualitative equivalence
  $\mathcal{H}f \in L^1(0, \infty) \iff \int_0^\infty f(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t < \infty$
  and the homogeneous upper bound
  $\|\mathcal{H}f\|_{L^1(0,\infty)} \le \int_0^\infty f(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t$
  hold unconditionally. However, because $\mathcal{H}f = \mathcal{Q}\bigl(f - (\int_0^\infty f)\theta\bigr)$
  is constructed by subtracting the unit-integral smooth positive function
  $\theta(t) = (1 + t)^{-2}$ (`OST-arXiv.tex`, lines 280–285), the operator $\mathcal{H}$ has
  one-dimensional kernel $\ker(\mathcal{H}) = \mathbb{R}\cdot\theta$ in $L^1(0, \infty)$. Evaluating
  at $f = \theta > 0$ gives $\mathcal{H}\theta(x) = 0$ for all $x > 0$ and hence
  $\|\mathcal{H}\theta\|_{L^1(0,\infty)} = 0$, whereas
  $\int_0^\infty \theta(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t = 2 > 0$. Moreover,
  along the perturbed smooth strictly positive family $f_\varepsilon(t) = \theta(t) + \varepsilon e^{-t}$
  ($\varepsilon > 0$), both quantities $A = \|\mathcal{H}f_\varepsilon\|_{L^1(0,\infty)} > 0$ and
  $B = \int_0^\infty f_\varepsilon(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t > 0$ are
  strictly positive (matching the convention on line 214), yet $\|\mathcal{H}f_\varepsilon\|_{L^1} =
  \varepsilon \|\mathcal{H}(e^{-t})\|_{L^1} \to 0$ as $\varepsilon \to 0^+$ while $B \to 2 > 0$.
  Consequently, no constant $c > 0$ satisfies the homogeneous lower bound
  $c \int_0^\infty f(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t \le \|\mathcal{H}f\|_{L^1(0,\infty)}$
  across strictly positive $f \in L^1(0, \infty)$ (even restricting to $\|\mathcal{H}f\|_{L^1} > 0$).
  Quantitative inspection of the necessity proof (`OST-arXiv.tex`, lines 342–359) shows that it
  bounds the logarithmically weighted integral by a universal multiple of the graph norm
  $\|\mathcal{H}f\|_{L^1(0,\infty)} + \|f\|_{L^1(0,\infty)}$.
- **Lean counterexample & kernel characterization**:
  - `Papers.arxiv_2603_21252.modifiedHardyOp_hardyPerturbKernel`
    (`Papers/arxiv_2603_21252/ModifiedContinuousHardy.lean`)
  - `Papers.arxiv_2603_21252.integral_hardyPerturbKernel_mul_log`,
    `Papers.arxiv_2603_21252.not_exists_pos_lower_bound_modifiedHardyOp`, and
    `Papers.arxiv_2603_21252.not_exists_pos_lower_bound_modifiedHardyOp_of_pos`
    (`Papers/arxiv_2603_21252/ModifiedContinuousNorm.lean`)
  - `Papers.arxiv_2603_21252.modifiedHardyOp_eq_zero_iff_ae_eq`
    (`Papers/arxiv_2603_21252/ModifiedContinuousNorm.lean`)
- **Amended statements**: The qualitative equivalence, unconditional upper bound, and two-sided
  graph-norm equivalence
  $\|\mathcal{H}f\|_{L^1(0,\infty)} + \|f\|_{L^1(0,\infty)} \approx \int_0^\infty f(t)\bigl[\ln(1 + 1/t) + \ln(1 + t)\bigr]\,\mathrm{d}t$
  (with explicit universal constants $\frac{1}{3}$ and $1 + \frac{1}{2\ln 2}$) are proved in:
  - `Papers.arxiv_2603_21252.integrableOn_modifiedHardyOp_iff` and
    `Papers.arxiv_2603_21252.integral_abs_modifiedHardyOp_le`
    (`Papers/arxiv_2603_21252/ModifiedContinuousHardy.lean`)
  - `Papers.arxiv_2603_21252.graph_norm_modifiedHardyOp_equiv` and
    `Papers.arxiv_2603_21252.exists_pos_consts_graph_norm_modifiedHardyOp`
    (`Papers/arxiv_2603_21252/ModifiedContinuousNorm.lean`)

---

### 3. Homogeneous Norm Lower Bound in Corollary 3.5

- **Compiled source location (`arXiv:2603.21252v1`)**: `OST-arXiv.tex`, Section 3, Corollary 3.5
  (`\label{cor:main2}`, lines 485–492; see also lines 205–208 and equation `\eqref{eq:discH}` on
  lines 431–435).
- **Mathematical note**: In exact parallel with Corollary 2.4, for positive sequences
  $a = (a_k)_{k \ge 1} \in \ell^1$, the qualitative equivalence
  $\tilde{\Gamma}a \in \ell^1 \iff \sum_{k=1}^\infty |a_k|\ln(k + 1) < \infty$ and the upper bound
  $\|\tilde{\Gamma}a\|_{\ell^1} \le 2\bigl(\gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1)\bigr)$
  hold unconditionally. (In `\eqref{eq:discH}` on line 433, the intermediate notation
  $(\Gamma(a - \lambda))_n$ omits the scalar factor $\sum_{j=1}^\infty a_j$ multiplying
  $\lambda_k = \frac{1}{k(k + 1)}$ before stating the explicit defining formula
  $\frac{1}{n}\sum_{k=1}^n a_k - \frac{1}{n+1}\sum_{k=1}^\infty a_k$; the scaled identity
  $\tilde{\Gamma}a = \Gamma\bigl(a - (\sum_{j=1}^\infty a_j)\lambda\bigr)$ is formalized in
  `Papers.arxiv_2603_21252.discreteModifiedHardyOp_eq_discreteHardyOp_sub`.) Because
  $\lambda_k = \frac{1}{k(k + 1)} > 0$ satisfies $\sum_{k=1}^\infty \lambda_k = 1$ and
  $(\Gamma\lambda)_n = \frac{1}{n + 1}$, one has $(\tilde{\Gamma}\lambda)_n = 0$ for every
  $n \ge 1$ (and $\ker(\tilde{\Gamma}) = \mathbb{R}\cdot\lambda$ on $\ell^1$), so
  $\|\tilde{\Gamma}\lambda\|_{\ell^1} = 0$ whereas
  $\gamma \sum_{k=1}^\infty \lambda_k + \sum_{k=1}^\infty \lambda_k \ln(k + 1) > \gamma > 0$.
  Moreover, along the perturbed strictly positive sequence family
  $a^{(\varepsilon)}_k = \lambda_k + \varepsilon \cdot 2^{-k}$ ($\varepsilon > 0$), both quantities
  $A = \|\tilde{\Gamma}a^{(\varepsilon)}\|_{\ell^1} > 0$ and
  $B = \gamma\sum_{k=1}^\infty a^{(\varepsilon)}_k + \sum_{k=1}^\infty a^{(\varepsilon)}_k\ln(k + 1) > 0$
  are strictly positive (matching line 214), while $\|\tilde{\Gamma}a^{(\varepsilon)}\|_{\ell^1} \to 0$
  as $\varepsilon \to 0^+$ and $B > \gamma > 0$. Adding $\|a\|_{\ell^1}$ restores the two-sided
  graph-norm equivalence
  $\|\tilde{\Gamma}a\|_{\ell^1} + \|a\|_{\ell^1} \approx \gamma \sum_{k=1}^\infty a_k + \sum_{k=1}^\infty a_k \ln(k + 1)$
  across all nonnegative sequences in $\ell^1$.
- **Lean counterexample & kernel characterization** (`Papers/arxiv_2603_21252/ModifiedDiscreteHardy.lean`):
  - `Papers.arxiv_2603_21252.discreteModifiedHardyOp_discretePerturbSeq`,
    `Papers.arxiv_2603_21252.weighted_tsum_discretePerturbSeq_pos`,
    `Papers.arxiv_2603_21252.not_exists_pos_lower_bound_discreteModifiedHardyOp`, and
    `Papers.arxiv_2603_21252.not_exists_pos_lower_bound_discreteModifiedHardyOp_of_pos`
  - `Papers.arxiv_2603_21252.discreteModifiedHardyOp_eq_zero_iff` and
    `Papers.arxiv_2603_21252.discreteModifiedHardyOp_lp_eq_zero_iff`
- **Amended statements** (`Papers/arxiv_2603_21252/ModifiedDiscreteHardy.lean`): The qualitative
  equivalence, $\gamma$-weighted upper bound, and two-sided graph-norm equivalence (with explicit
  universal constants $\frac{1}{3}$ and $4$) are proved in:
  - `Papers.arxiv_2603_21252.memℓp_one_discreteModifiedHardyOp_iff`
  - `Papers.arxiv_2603_21252.tsum_abs_discreteModifiedHardyOp_le`
  - `Papers.arxiv_2603_21252.discreteModifiedHardyOp_graph_norm_bounds`,
    `Papers.arxiv_2603_21252.exists_discreteModifiedHardyOp_graph_norm_equiv`, and
    `Papers.arxiv_2603_21252.norm_lp_discreteModifiedHardyOp_add_norm_bounds`

## Source & Attribution

- **Title**: *A sharp logarithmic condition for the Hardy operator on $L^{1}(0,\infty)$ and $\ell^1$*
- **Authors / Creators**: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- **Source**: `arXiv:2603.21252v1` — https://arxiv.org/abs/2603.21252
- **Copyright**: Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
  (retained under the source license).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Consistent with Section 5 of `CC BY 4.0`
  (Disclaimer of Warranties and Limitation of Liability), the source work is provided without
  warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2603_21252.lean` and
  `Papers/arxiv_2603_21252/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2603.21252v1`; modifications consist of
  translating the mathematical definitions, statements, examples, and proofs into Lean 4 and
  recording formalization repairs for statement discrepancies documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors.

## Mathematical Scope & Verification

All compiled definitions, examples, remarks, propositions, theorems, and corollaries in Sections
1–3 of `arXiv:2603.21252v1` are formalized inside `namespace Papers.arxiv_2603_21252` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s,
**zero** external `megatheorem` axioms, and **zero** open-conjecture assumptions:

- **Endpoint $L^1(0,\infty)$ obstruction and modified continuous Hardy operator**: For $f \in
  L^1(0,\infty)$, integrability of the averaging Hardy transform
  $\mathcal{Q}f(x) = \frac{1}{x}\int_0^x f(t)\,\mathrm{d}t$ on $(0,\infty)$ forces
  $\int_0^\infty f(t)\,\mathrm{d}t = 0$ (Proposition 2.1), and even mean-zero functions in
  $L^1(0,\infty)$ need not map into $L^1(0,\infty)$ (Remark 2.2). Perturbing $f$ by the smooth
  unit-integral kernel $\theta(t) = (1 + t)^{-2}$ produces the modified continuous Hardy operator
  $$\mathcal{H}f(x) = \frac{1}{x}\int_0^x f(t)\,\mathrm{d}t - \frac{1}{1 + x}\int_0^\infty f(t)\,\mathrm{d}t,$$
  whose global $L^1(0,\infty)$ integrability is characterized on nonnegative functions in
  $L^1(0,\infty)$ by the symmetric logarithmic condition
  $$\int_0^\infty f(t)\left[\ln\left(1 + \frac{1}{t}\right) + \ln(1 + t)\right]\mathrm{d}t
    = \int_0^\infty f(t)\ln\left(2 + t + \frac{1}{t}\right)\mathrm{d}t < \infty$$
  (Theorem 2.3 and Corollary 2.4).
- **Endpoint $\ell^1$ obstruction and modified discrete Hardy operator**: Modeling 1-indexed real
  sequences $(a_k)_{k \ge 1}$ on `ℕ+ → ℝ` with Mathlib's `Memℓp` predicate and Banach spaces
  `lp (fun _ : ℕ+ ↦ ℝ) p`, summability of the running Cesàro mean
  $(\Gamma a)_n = \frac{1}{n}\sum_{k=1}^n a_k$ for $a \in \ell^1$ forces
  $\sum_{k=1}^\infty a_k = 0$ (Proposition 3.3). Subtracting the corrective term associated with
  $\lambda_k = \frac{1}{k(k + 1)}$ yields the modified discrete Hardy operator
  $$(\tilde{\Gamma}a)_n = \frac{1}{n}\sum_{k=1}^n a_k - \frac{1}{n + 1}\sum_{k=1}^\infty a_k,$$
  which maps a positive (or nonnegative) sequence $a \in \ell^1$ into $\ell^1$ if and only if
  $\sum_{k=1}^\infty a_k \ln(k + 1) < \infty$ (Theorem 3.4 and Corollary 3.5).
- **Classical $L^p$ / $\ell^p$ Hardy bounds and local $L\log^+ L$ theory**: Both the continuous
  $L^p(0,\infty)$ Hardy inequality ($1 < p < \infty$) and Hardy's 1920 discrete $\ell^p$ inequality
  (Theorem 3.2) are proved together with sharpness of $(p / (p - 1))^p$ (and operator norm
  $p / (p - 1)$ on $\ell^p(\mathbb{N}_+)$), alongside Hardy and Littlewood's local $L\log^+ L$
  estimates on $(0, a)$ (Theorem 1.1).
- **Statement discrepancies (`## Formalization Notes`)**: In Theorem 1.1, the multiplicative constants depend on
  the endpoint $a > 0$; and in Corollaries 2.4 and 3.5, $\ker(\mathcal{H}) = \mathbb{R}\theta$ and
  $\ker(\tilde{\Gamma}) = \mathbb{R}\lambda$ are spanned by strictly positive elements, so the
  two-sided norm equivalences hold for the graph norms $\|\mathcal{H}f\|_{L^1} + \|f\|_{L^1}$ and
  $\|\tilde{\Gamma}a\|_{\ell^1} + \|a\|_{\ell^1}$ (whereas the upper bounds hold homogeneously).
  See `## Formalization Notes` for full details and Lean counterexample declarations.

## Section-to-Module Mapping

| Paper Section (`arXiv:2603.21252v1`) | Lean Module | Key Declarations (`Papers.arxiv_2603_21252.*`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2603_21252.lean` | Re-exports all seven section modules |
| Core operators, kernels & weight (`\eqref{eq:Qdef}`, `\eqref{eq:pertubHardy}`, `\eqref{eq:disH}`, `\eqref{eq:discH}`) | `Papers/arxiv_2603_21252/Defs.lean` | `hardyAvgOp`, `eHardyAvgOp`, `hardyPerturbKernel`, `modifiedHardyOp`, `hardyLogWeight`, `discreteHardyOp`, `discretePerturbSeq`, `discreteModifiedHardyOp` |
| §1 ($L^p$ Hardy, $f_0$) & §2 (Proposition 2.1, Remark 2.2) | `Papers/arxiv_2603_21252/ContinuousLpAndEndpoint.lean` | `integral_hardyAvgOp_rpow_le`, `sharp_const_hardyAvgOp_rpow_le`, `hardyEndpointCounterexample`, `not_integrableOn_hardyAvgOp_hardyEndpointCounterexample`, `integral_Ioi_eq_zero_of_integrableOn_hardyAvgOp`, `integrableOn_hardyAvgOp_iff_ae_eq_zero_of_nonneg`, `hardyMeanZeroCounterexample` |
| §1 Theorem 1.1 | `Papers/arxiv_2603_21252/HardyLittlewoodLocal.lean` | `not_exists_uniform_const_hardyAvgOp_Ioo_le_posLog`, `not_exists_uniform_const_posLog_le_hardyAvgOp_Ioo`, `exists_const_integral_hardyAvgOp_Ioo_le_posLog`, `exists_const_integral_mul_posLog_Ioo_le`, `exists_const_integral_mul_posLog_Ioo_le_of_integrableOn` |
| §2 Modified Continuous Hardy (Theorem 2.3, Corollary 2.4 characterization & upper bound) | `Papers/arxiv_2603_21252/ModifiedContinuousHardy.lean` | `contDiffOn_hardyPerturbKernel`, `integral_hardyPerturbKernel`, `modifiedHardyOp_eq_hardyAvgOp_sub`, `modifiedHardyOp_eq_split`, `integrableOn_modifiedHardyOp_of_log_integrable`, `integrableOn_mul_log_of_integrableOn_modifiedHardyOp`, `integrableOn_modifiedHardyOp_iff`, `integral_abs_modifiedHardyOp_le` |
| §2 Corollary 2.4 kernel, lower-bound refutation, graph-norm equivalence & witness | `Papers/arxiv_2603_21252/ModifiedContinuousNorm.lean` | `integral_hardyPerturbKernel_mul_log`, `modifiedHardyOp_eq_zero_iff_ae_eq`, `not_exists_pos_lower_bound_modifiedHardyOp`, `not_exists_pos_lower_bound_modifiedHardyOp_of_pos`, `graph_norm_modifiedHardyOp_equiv`, `expDecayWitness_mem_domain_and_pos` |
| §3 Discrete $L^p$ Hardy & Endpoint Obstruction (Definition 3.1, Theorem 3.2, Proposition 3.3) | `Papers/arxiv_2603_21252/DiscreteLpAndEndpoint.lean` | `memℓp_one_iff_summable`, `memℓp_and_tsum_discreteHardyOp_rpow_le`, `exists_tsum_discreteHardyOp_rpow_gt_of_lt`, `discreteHardyCLM`, `norm_discreteHardyCLM`, `not_memℓp_one_discreteHardyOp_discretePerturbSeq`, `tsum_eq_zero_of_memℓp_one_discreteHardyOp` |
| §3 Modified Discrete Hardy (Theorem 3.4, Corollary 3.5, kernel, graph-norm equivalence & witness) | `Papers/arxiv_2603_21252/ModifiedDiscreteHardy.lean` | `discreteModifiedHardyOp_eq_split`, `memℓp_one_discreteModifiedHardyOp_of_log_summable`, `summable_mul_log_of_memℓp_one_discreteModifiedHardyOp`, `memℓp_one_discreteModifiedHardyOp_iff`, `tsum_abs_discreteModifiedHardyOp_le`, `discreteModifiedHardyOp_eq_zero_iff`, `not_exists_pos_lower_bound_discreteModifiedHardyOp_of_pos`, `discreteModifiedHardyOp_graph_norm_bounds`, `geometricHalfSeq_spec` |
