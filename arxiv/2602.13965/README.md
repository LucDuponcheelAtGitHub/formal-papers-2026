# The Local Minimality of Differentiable Functions (`arXiv:2602.13965v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Tien-Son Pham, *"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Tien-Son Pham, *"The local minimality of differentiable functions"*, `arXiv:2602.13965v1` (`TaylorPolynomial.tex`), together with compiling counterexamples and adjusted formulations under standard Lean axioms.

1. **Non-symmetric matrices in Example 1.1(ii) (`TaylorPolynomial.tex` lines 103–104)**
   - **Source statement**: For $f \colon \mathbb{R}^n \to \mathbb{R}$, $x \mapsto \frac{1}{2}\langle Ax, x \rangle + R(x)$, where $A$ is a nonsingular $n \times n$ matrix and $R$ is of class $C^2$ with $T^2 R(0) \equiv 0$, $T^2 f(0)$ has a local minimum at $0$ if and only if $f$ has a local minimum at $0$.
   - **Note**: Because $\nabla(\frac{1}{2}\langle Ax, x \rangle) = \frac{1}{2}(A + A^T)x$, nonsingularity of $A$ alone does not ensure that $0$ is an isolated critical point of $T^2 f(0)$ when $A$ is not symmetric. On $\mathbb{R}^2$, taking the nonsingular skew-symmetric matrix $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ ($\det A = 1$) and $R(x_1, x_2) = -x_1^4$ gives $\langle Ax, x \rangle = 0$ identically, so $T^2 f(0) \equiv 0$ has a local minimum at $0$ whereas $f(x_1, x_2) = -x_1^4$ does not.
   - **Lean formalization**: `Papers.arxiv_2602_13965.exists_counterexample_example1_1_ii_nonsymmetric` (`Examples.lean`) constructs this counterexample, and `Papers.arxiv_2602_13965.example1_1_ii_of_isUnit_add_transpose` / `example1_1_ii_of_isSymm` prove the equivalence under `IsUnit (A + Aᵀ)` (in particular when `A` is symmetric and nonsingular).

2. **Pointwise vs. neighbourhood lower semicontinuity in Lemma 2.5 (`TaylorPolynomial.tex` line 179)**
   - **Source statement**: Assumes each $f_i \colon \mathbb{R}^n \to \mathbb{R}$ ($i = 1, \dots, m$, $m \ge 2$) is *"lower semicontinuous at $\overline{x}$"* and all but one are Lipschitz around $\overline{x}$, concluding $\partial(f_1 + \cdots + f_m)(\overline{x}) \subset \partial f_1(\overline{x}) + \cdots + \partial f_m(\overline{x})$.
   - **Note**: The Mordukhovich limiting subdifferential $\partial f_1(\overline{x})$ depends on Fréchet subdifferentials at nearby points $x_k \to \overline{x}$ with $f_1(x_k) \to f_1(\overline{x})$, so lower semicontinuity at the single point $\overline{x}$ is insufficient. On $\mathbb{R}^n$ ($n \ge 1$), let $H \colon \mathbb{R} \to \mathbb{R}$ be a $\mathbb{Q}$-linear functional with $H(1) = 1$ and $H(\sqrt{2}) = 0$ (whose absolute value is unbounded on every nonempty open interval) and set $u(t) := -\frac{2}{\pi}\arctan|H(t)| \in (-1, 0]$. Taking $f_1(x) := -\|x\| + \|x\|^2 u(x_1)$ (continuous at $0$, hence lower semicontinuous at $0$) and $f_2(x) := \|x\| + \|x\|^2$ (locally Lipschitz around $0$ and globally lower semicontinuous) gives $(f_1 + f_2)(x) = \|x\|^2(1 + u(x_1)) \ge 0 = (f_1 + f_2)(0)$, so $0 \in \partial(f_1 + f_2)(0)$, whereas $\widehat{\partial} f_1(z) = \emptyset$ everywhere and hence $\partial f_1(0) = \emptyset$ and $0 \notin \partial f_1(0) + \partial f_2(0)$.
   - **Lean formalization**: `Papers.arxiv_2602_13965.exists_counterexample_sum_rule_pointwise_lsc` (`Preliminaries.lean`) formalizes this counterexample, and `Papers.arxiv_2602_13965.limitingSubdiffReal_sum_subset` proves the inclusion assuming lower semicontinuity on a neighbourhood of $\overline{x}$ (which holds in all Section 3 applications, where the functions are $C^r$ around $\overline{x}$).

3. **Constant-term index convention in $T^r f(z)(x)$ (`TaylorPolynomial.tex` lines 190–192)**
   - **Source statement**: Defines $T^r f(z)(x)$ as a sum over $j = 1, \dots, r$, omitting the $j = 0$ term $f(z)$.
   - **Note**: Without the $j = 0$ term $g(z)$, nonzero constant functions $g \equiv 1$ satisfy $T^r g(z) \equiv 0$ for all $z \in \Sigma$ while violating the relative flatness value bound $|g(x)| \le c\,\mathrm{dist}(x, \Sigma)^r$ near $\overline{x} \in \Sigma$; similarly, Corollaries 3.4–3.6 require the constant term $f(\overline{x})$ in $T^r f(\overline{x})$ and $T^{r-1} f(\overline{x})$.
   - **Lean formalization**: `TaylorFlatness.lean` defines `taylorPoly` ($j = 0, \dots, r$) alongside `taylorPolyReduced` ($j = 1, \dots, r$) with the exact bridge `taylorPoly_eq_add_taylorPolyReduced`, and `Papers.arxiv_2602_13965.exists_counterexample_taylorPolyReduced_bounds` (`MainTheoremCounterexamples.lean`) exhibits the constant-function obstruction for `taylorPolyReduced`.

4. **General non-isolated $\Sigma$ and boundary degree $r = 1$ in Theorem 3.2 and Remark 3.3(i) (`TaylorPolynomial.tex` lines 219–299, 430–432)**
   - **Source statement**: Claims that for any locally closed set $\Sigma \subset \mathbb{R}^n$ containing $\{x \in V \mid \nabla f(x) = 0\}$ and any $r \ge 1$, conditions (i)–(v) are all equivalent at a local minimum $\overline{x}$ of $f$, and in Remark 3.3(i) that `(iv) ⇔ (v)` holds unconditionally.
   - **Discrepancy (non-isolated $\Sigma$, $r \ge 2$)**: The proof of `(i) ⇒ (iii)` (lines 287–290) invokes the Bochnak–Łojasiewicz inequality $|T(x) - T(\overline{x})| \le c_1 \|x - \overline{x}\| \|\nabla T(x)\|$, which controls distance to $\overline{x}$ rather than distance to a general non-isolated set $\Sigma$. On $\mathbb{R}$ with $f(x) = x^{2r}$ ($r \ge 2$), $\Sigma = \{0\} \cup \{\pm 1/k : k \ge 1\}$, and $\overline{x} = 0$, conditions (i), (ii), (iv), and (v) all hold whereas (iii) (`HasGradientLojasiewicz`) fails along the midpoints of $(1/(k+1), 1/k)$.
   - **Discrepancy (boundary degree $r = 1$)**: At $r = 1$ (permitted on line 187), $\mathrm{dist}(x, \Sigma)^{r-1} = \mathrm{dist}(x, \Sigma)^0 = 1$ everywhere, whereas $\nabla f(\overline{x}) = 0$ at any local minimum $\overline{x}$, so (iii) and (v) fail whenever $\overline{x} \in \Sigma$ (for instance $f \equiv 0$, $\Sigma = \mathbb{R}^n$, $\overline{x} = 0$). Consequently, Remark 3.3(i)'s unconditional equivalence `(iv) ⇔ (v)` also requires $r \ge 2$ (while `(v) ⇒ (iv)` holds for all $r \ge 1$).
   - **Lean formalization**: `Papers.arxiv_2602_13965.exists_counterexample_mainTheorem_item3` and `Papers.arxiv_2602_13965.exists_counterexample_mainTheorem_r_eq_one` (`MainTheoremCounterexamples.lean`) prove both counterexamples; `MainTheorem.lean` establishes the 4-way equivalence `(i) ⇔ (ii) ⇔ (iv) ⇔ (v)` for general locally closed $\Sigma$ and $r \ge 2$ (`localMin_stability_tfae_of_two_le`), the 3-way equivalence `(i) ⇔ (ii) ⇔ (iv)` for $r \ge 1$ (`localMin_stability_tfae_of_one_le`), the unconditional equivalence `(iv) ⇔ (v)` for $r \ge 2$ (`hasMixedLojasiewicz_iff_hasHornLojasiewicz`), and the full 5-way equivalence `(i) ⇔ (ii) ⇔ (iii) ⇔ (iv) ⇔ (v)` in the isolated-singularity case $\Sigma = \{\overline{x}\}$ (`localMin_stability_singleton_tfae_of_two_le` and `localMin_stability_singleton_tfae_of_pos_dim`).

5. **Anchor point in Corollary 3.4(i) (`TaylorPolynomial.tex` lines 451, 464)**
   - **Source statement**: Assumes $T^r f(\cdot)$ is constant on $\Sigma \cap \mathbb{B}_\delta(\overline{x})$ and writes in the proof (line 464) that $T^r f(\overline{x}) - f \in \mathcal{F}_r^\Sigma(\overline{x})$.
   - **Note**: Under either side of the equivalence (`IsLocalMin f xBar` or `IsLocalMin (taylorPoly r f xBar) xBar`), $\nabla f(\overline{x}) = \nabla(T^r f(\overline{x}))(\overline{x}) = 0$, so $\{x \in V \mid \nabla f(x) = 0\} \subset \Sigma$ forces $\overline{x} \in \Sigma$.
   - **Lean formalization**: `Papers.arxiv_2602_13965.isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz` (`Corollaries.lean`) states constancy directly as `∀ z ∈ Σ ∩ Metric.closedBall xBar δ₀, ∀ x, taylorPoly r f z x = taylorPoly r f xBar x`.

6. **Boundary degree $r = 1$ in Corollary 3.6 (`TaylorPolynomial.tex` lines 526–532)**
   - **Source statement**: Inherits the standing assumption $r \ge 1$ from line 187.
   - **Note**: At $r = 1$ in dimension $n = 0$, $\|\nabla f(0)\| = 0 < c\,\|0\|^{1 - 1}$ for all $c > 0$ (and for $n \ge 1$, $\nabla T^1 f(\overline{x})$ is constant so the hypothesis is vacuous).
   - **Lean formalization**: `Papers.arxiv_2602_13965.hasGradientLojasiewicz_singleton_of_taylorPoly_isolated` (`Corollaries.lean`) states $r \ge 2$, holding uniformly in all dimensions $n \ge 0$.

7. **Proof notation typo in Corollary 3.9 (`TaylorPolynomial.tex` line 598)**
   - **Source proof**: Line 598 writes $|h(x) - h(\overline{x})| \le \epsilon\,\mathrm{dist}(x, \Sigma)^r$ instead of the statement's hypothesis $|h(x) - h(\overline{x})| \le \epsilon\,\|\nabla f(x)\|^r$ (immediately used on line 602 via $\|\nabla f(x)\| \le L\,\mathrm{dist}(x, \Sigma)$).
   - **Lean formalization**: `Papers.arxiv_2602_13965.isLocalMin_add_of_gradient_pow_bound` (`Corollaries.lean`) proves the theorem directly from the stated hypothesis $|h(x) - h(\overline{x})| \le \epsilon\,\|\nabla f(x)\|^r$.

## Source & Attribution

- **Title**: *The local minimality of differentiable functions*
- **Author(s)**: Tien-Son Pham
- **Copyright**: Copyright © 2026 Tien-Son Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13965 (`arXiv:2602.13965v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, corollary, example, and counterexample in `Papers.arxiv_2602_13965` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including self-contained Lean proofs of the Bochnak–Łojasiewicz polynomial gradient inequality (`BochnakLojasiewicz.lean`) and the Bierstone–Milman real-analytic Łojasiewicz distance and gradient inequalities (`AnalyticLojasiewicz.lean`).
- **Carrier**: Euclidean space `EuclideanSpace ℝ (Fin n)` equipped with the standard inner product and Euclidean norm.
- **Expository remarks**: Bibliographic pointers in Remarks 3.3(ii) (literature equivalence with $\Sigma$-$C^0$- and $\Sigma$-$V$-sufficiency of relative jets) and 3.8 (symbolic polynomial local-minimum decision algorithms) are narrative literature remarks rather than formal claims of the paper and are omitted; all mathematical definitions, lemmas, theorems, corollaries, examples, and mathematical remarks (`Remark 2.2(i)-(ii)`, `Remark 3.3(i)`, `Remark 3.3(iii)`) are formalized.
- **Statement clarifications**: Minor statement edge cases in Example 1.1(ii), Lemma 2.5, the Section 3 Taylor sum index convention, Theorem 3.2, Remark 3.3(i), Corollary 3.4(i), and Corollary 3.6 are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_13965/Preliminaries.lean` | Section 2.1–2.2 (`Lemma 2.3`–`2.5`, `Remark 2.2`) | `edistToSet`, `IsLocallyClosedAt`, `effectiveDomain`, `IsProperExtended`, `frechetSubdiffRn`, `limitingSubdiffRn`, `limitingSubdiffReal_norm_sub`, `zero_mem_limitingSubdiffReal_of_isLocalMinOn`, `limitingSubdiffReal_sum_subset`, `exists_counterexample_sum_rule_pointwise_lsc` |
| `Papers/arxiv_2602_13965/BochnakLojasiewicz.lean` | Section 3 (Bochnak–Łojasiewicz inequality) | `exists_bochnak_lojasiewicz_mvPolynomial`, `exists_bochnak_lojasiewicz_multilinear_sum` |
| `Papers/arxiv_2602_13965/TaylorFlatness.lean` | Section 3 (`T^r f`, `H_r^Σ`, `F_r^Σ`, `Lemma 3.1`) | `taylorPoly`, `taylorPolyReduced`, `hornNhd`, `flatPerturbSet`, `flatPerturbSet_bounds`, `flatPerturbSet_edist_bounds` |
| `Papers/arxiv_2602_13965/AnalyticLojasiewicz.lean` | Section 3 (`Remark 3.3(iii)`) & Cauchy flat primitives | `exists_analyticAt_zero_dist_lojasiewicz`, `exists_analyticAt_gradient_lojasiewicz`, `contDiff_cauchyFlatExp`, `cauchyFlatExp_comp_coord_mem_flatPerturbSet`, `coord_pow_succ_mul_mem_flatPerturbSet` |
| `Papers/arxiv_2602_13965/MainTheorem.lean` | Section 3 (`Theorem 3.2`, `Remark 3.3(i)`) | `IsFlatPerturbStable`, `HasValueLojasiewicz`, `HasGradientLojasiewicz`, `HasMixedLojasiewicz`, `HasHornLojasiewicz`, `hasMixedLojasiewicz_iff_hasHornLojasiewicz`, `localMin_stability_tfae_of_one_le`, `localMin_stability_tfae_of_two_le`, `localMin_stability_singleton_tfae_of_two_le`, `localMin_stability_singleton_tfae_of_pos_dim` |
| `Papers/arxiv_2602_13965/MainTheoremCounterexamples.lean` | Section 3 (`Lemma 3.1`, `Theorem 3.2`, `Remark 3.3(i)`) | `exists_counterexample_taylorPolyReduced_bounds`, `exists_counterexample_mainTheorem_item3`, `exists_not_localMin_hasMixed_not_hasGradient`, `exists_counterexample_mainTheorem_r_eq_one` |
| `Papers/arxiv_2602_13965/Corollaries.lean` | Section 3 (`Remark 3.3(iii)`, `Corollaries 3.4`–`3.6`, `3.9`) | `exists_analyticAt_hasGradientLojasiewicz`, `localMin_stability_tfae_of_analyticAt`, `isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz`, `isLocalMin_add_of_hasHornLojasiewicz`, `isLocalMin_iff_isLocalMin_taylorPoly_singleton`, `hasGradientLojasiewicz_singleton_of_taylorPoly_isolated`, `isLocalMin_add_of_gradient_pow_bound` |
| `Papers/arxiv_2602_13965/Examples.lean` | Section 1 (`Example 1.1(i)–(ii)`) & Section 3 (`Example 3.7(i)–(ii)`) | `example1_1_i`, `exists_counterexample_example1_1_ii_nonsymmetric`, `example1_1_ii_of_isUnit_add_transpose`, `example1_1_ii_of_isSymm`, `example3_7_i`, `example3_7_ii_gradient_bound`, `example3_7_ii_not_isLocalMin` |
