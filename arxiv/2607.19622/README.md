# Formalization of *Negative-index $u$-deformed homogeneous functions and Ramanujan partial theta functions* (`arXiv:2607.19622v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing Ronald Orozco López, *Negative-index $u$-deformed homogeneous functions and Ramanujan partial theta functions* (`arXiv:2607.19622v1`, `main.tex`). All other definitions, propositions, theorems, corollaries, and examples in the preprint hold as stated under the paper's standing assumptions ($0 < q < 1$, $x \ne 0$).

---

### 1. Imaginary Period of $q^\alpha$ in Theorem 1(2)(c) and Remark 1

- **Source location**: Section 3.3, Theorem 1 (`main.tex` lines 371–391, item 2(c) at line 388, and proof at lines 395–414) and Remark 1 (`main.tex` lines 416–433), in `arXiv:2607.19622v1`.
- **Statement in preprint**: For $0 < q < 1$, $x \ne 0$, $u \in \mathbb{C}$, and $\alpha \in \mathbb{C}$, Theorem 1(2)(c) states that if $\alpha \notin \mathbb{N}_0$ and $|u| > q$, then $\mathrm{R}_\alpha(x, y; u \mid q)$ has radius of convergence zero in $y$ (and Remark 1 states the same for the undeformed case $u = 1$).
- **Note**: Because $0 < q < 1$, the complex exponential map $\alpha \mapsto q^\alpha = \exp(\alpha \ln q)$ is periodic with imaginary period $2 \pi i / \ln q$. Whenever
  $$\alpha = n + \frac{2 \pi i m}{\ln q}, \qquad n \in \mathbb{N}_0,\; m \in \mathbb{Z} \setminus \{0\},$$
  one has $\alpha \in \mathbb{C} \setminus \mathbb{N}_0$, yet $q^\alpha = q^n$ and $q^{-\alpha} = q^{-n}$. Consequently $(q^{-\alpha}; q)_k = (q^{-n}; q)_k = 0$ and $\begin{bmatrix} \alpha \\ k \end{bmatrix}_q = 0$ for every $k > n$, so the series defining $\mathrm{R}_\alpha(x, y; u \mid q)$ terminates at degree $n$ and defines a polynomial in $y$ with infinite radius of convergence even when $|u| > q$. (Notice that Theorem 1(2)(a) and Theorem 1(2)(b) remain valid as stated for all $\alpha \in \mathbb{C}$, since polynomial termination only enlarges the domain of analyticity to $\mathbb{C}$; likewise, Corollary 1 restricts to negative integer orders $\alpha = -m$ with $m \ge 1$, which are real and therefore unaffected.)
- **Counterexample in Lean**: `Papers.arxiv_2607_19622.errata_conver_complex_period_counterexample` in `Papers/arxiv_2607_19622/DeformedHomogeneous.lean` sets $q = 1 / 2 \in (0, 1)$, $x = 1 \ne 0$, $u = 1 \in \mathbb{C}$ ($|u| = 1 > q$), and $\alpha = 2 \pi i / \ln(1 / 2) \in \mathbb{C} \setminus \mathbb{N}_0$, verifying that all standing and local hypotheses hold while $\mathrm{R}_\alpha(1, y; 1 \mid 1 / 2) = 1$ for every $y \in \mathbb{C}$, the defining series converges for every $y \in \mathbb{C}$, and `(deformedHomogeneousPSeries α x u q).radius = ⊤`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2607_19622.not_summable_deformedHomogeneousTerm_of_gt` and `Papers.arxiv_2607_19622.deformedHomogeneousPSeries_radius_eq_zero_of_gt` replace $\alpha \notin \mathbb{N}_0$ over $\mathbb{C}$ with the exact non-termination condition $\forall n \in \mathbb{N}, q^\alpha \ne q^n$ (and `undeformedHomogeneousPSeries_radius_eq_zero` does the same for Remark 1).
  - `Papers.arxiv_2607_19622.not_summable_deformedHomogeneousTerm_of_real_not_nat` and `Papers.arxiv_2607_19622.deformedHomogeneousPSeries_radius_eq_zero_of_real_not_nat` recover the verbatim condition $\alpha \notin \mathbb{N}_0$ for all real orders $\alpha \in \mathbb{R}$.

---

### 2. Omitted $x^{-1}$ Prefactor in the First Display of Example 2

- **Source location**: Section 5, Example 2 (`main.tex` lines 798–821, first display at lines 801–805), in `arXiv:2607.19622v1`.
- **Statement in preprint**: Setting $\alpha = -1$, the first display of Example 2 writes
  $$F_{-1}(x, y) = \mathrm{R}_{-1}(x, y; u \mid q) = \Theta\left(-\frac{y}{q x}, \frac{u}{q}\right)$$
  before substituting into the proportional functional-difference equation, Eq. (23).
- **Note**: By the negative-order expansion, Eq. (19), at $\alpha = 1$ — as stated in the proof of Theorem 3 (`main.tex` line 889) and in Example 5 (`main.tex` line 982) — the constant term of $\mathrm{R}_{-1}(x, y; u \mid q)$ at $y = 0$ is $x^{-1}$ rather than $1$, so the identity requires a leading factor of $x^{-1}$:
  $$\mathrm{R}_{-1}(x, y; u \mid q) = x^{-1} \Theta\left(-\frac{y}{q x}, \frac{u}{q}\right).$$
  Because every term of the proportional functional-difference equation, Eq. (23), carries the same factor $x^{-1}$, multiplying Eq. (23) by $x$ cancels $x^{-1}$ across all four terms; hence the resulting functional identity for $\Theta$ in the second display of Example 2 (`main.tex` lines 809–816) holds verbatim for all $x \ne 0$.
- **Counterexample in Lean**: `Papers.arxiv_2607_19622.errata_example2_prefactor_counterexample` in `Papers/arxiv_2607_19622/OperatorsAndPantograph.lean` verifies at $q = 1 / 2 \in (0, 1)$, $u = 1 / 4$ ($|u| < q$, $u \ne 0$), $x = 2 \ne 0$, and $y = 0$ that $\mathrm{R}_{-1}(2, 0; 1 / 4 \mid 1 / 2) = 1 / 2 \ne 1 = \Theta(0, 1 / 2)$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2607_19622.deformedHomogeneous_neg_one` and `Papers.arxiv_2607_19622.formalDeformedHomogeneous_neg_one` (`Papers/arxiv_2607_19622/DeformedHomogeneous.lean`) prove $\mathrm{R}_{-1}(x, y; u \mid q) = x^{-1} \Theta(-y / (q x), u / q)$.
  - `Papers.arxiv_2607_19622.partialTheta_pantograph` and `Papers.arxiv_2607_19622.formalPartialTheta_pantograph` (`Papers/arxiv_2607_19622/OperatorsAndPantograph.lean`) prove the partial-theta functional identity in the second display of Example 2 (`main.tex` lines 809–816) as written for all $x \ne 0$.

## Source & Attribution

- **Title**: *Negative-index $u$-deformed homogeneous functions and Ramanujan partial theta functions*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2026 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19622 (`arXiv:2607.19622v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes `arXiv:2607.19622v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproven conjecture hypotheses. Every mathematical definition, proposition, theorem, corollary, and worked example across Sections 2–7 of the preprint (Sections 1 and 8 contain introductory narrative and open research directions without formal theorems) is formalized inside `namespace Papers.arxiv_2607_19622` across the five modules below.

For $0 < q < 1$, $u, \alpha \in \mathbb{C}$, and $x \in \mathbb{C} \setminus \{0\}$, the preprint studies the complex-order $u$-deformed homogeneous functions
$$\mathrm{R}_\alpha(x, y; u \mid q) = \sum_{k=0}^{\infty} \begin{bmatrix} \alpha \\ k \end{bmatrix}_q u^{\binom{k}{2}} x^{\alpha - k} y^k$$
both as formal power series in $\mathbb{C}[\![X]\!]$ and as analytic functions of $y \in \mathbb{C}$:

1. **Analytic threshold and $q$-calculus structure (Sections 2–5)**:
   - Representation via Orozco's $u$-deformed basic hypergeometric series ${}_2\Phi_0(q^{-\alpha}, 0; -; q, u, q^\alpha y / x)$ (Proposition 1) and via the $u$-deformed $q$-exponential operator $\mathcal{E}(y D_{q,x} \mid u)$ acting on $x^\alpha$ (Proposition 3).
   - Sharp convergence trichotomy at $|u| = q$ (Theorem 1 and Corollary 1): entireness in $y$ for $|u| < q$, convergence on $|y / x| < |q^{-\alpha}|$ for $|u| = q$, and zero radius of convergence in $y$ for $|u| > q$ whenever $\forall n \in \mathbb{N}, q^\alpha \ne q^n$.
   - Binomial-type recurrences, iterated Jackson $q$-derivatives in both arguments (Proposition 2), and pantograph-type and proportional functional-difference equations coupling the scales $y$, $q y$, $q^2 y$, $u y$, and $u q y$ (Theorem 2 and Examples 1–3).
2. **Triangular partial-theta equivalence in the negative-index sector (Section 6)**:
   - Finite triangular decomposition of $\mathrm{R}_{-n - 1}(x, y; u \mid q)$ ($n \in \mathbb{N}_0$) into shifted Ramanujan partial theta functions $\Theta(-y / (q^{n + 1 - i} x), u / q)$ (Theorem 3), characteristic-free triangular $q$-binomial inversion recovering $\Theta(-y / (q^{n + 1} x), u / q)$ from $\mathrm{R}_{-n + k - 1}(x, y; u \mid q)$ (Corollary 2), low-order expansions (Examples 4–5), and locally uniform scaled asymptotics of $x^{n + 1} \mathrm{R}_{-n - 1}(x, q^n y; u \mid q)$ as $n \to \infty$ when $|u| < q$ (Theorem 4).
3. **Classical $q$-special regimes (Section 7)**:
   - Boundary Cauchy specialization $u = q$ ($\mathrm{P}_\alpha(x, y \mid q) = \mathrm{R}_\alpha(x, -y; q \mid q)$), where $\Theta(z, 1) = (1 - z)^{-1}$ turns the negative-index correspondence into a finite rational decomposition, inverse rational transform, and locally uniform rational limit on $|y / x| < q$ (Corollaries 3–5).
   - Genuine partial-theta specializations for Stieltjes–Wigert-type parameters $u = q^b$ ($b \ge 2$, $\mathrm{s}_{\alpha, b}(x, y; q) = \mathrm{R}_\alpha(x, -q y; q^b \mid q)$, including the Gaussian $q^{k^2}$ weight at $b = 2$, Corollaries 6–8) and half-integer Exton-type parameters $u = q^{b + 1/2}$ ($b \ge 1$, $\mathcal{E}_{\alpha, b}(x, y; q)$).

---

## Section-to-Module Mapping

| Preprint section | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 2 (`main.tex` lines 99–233) & Section 6.1 (`main.tex` line 855) | `Papers/arxiv_2607_19622/Preliminaries.lean` | `multiQPochhammer`, `qPochhammer_eq_sum_qBinom`, `genQBinom`, `genQBinom_add_one_succ`, `genQBinom_add_one_succ'`, `genQBinom_eq_qPochhammer_div`, `genQBinom_neg`, `deformedBasicHypergeom`, `deformedBasicHypergeom_pow_eq`, `deformedBasicHypergeom_half_int_eq`, `jacksonDiff`, `formalJacksonDiff`, `jacksonDiff_iter_mul_brace`, `jacksonDiff_iter_zpow_neg`, `jacksonDiff_iter_eq_sum`, `partialTheta`, `formalPartialTheta` |
| Section 3 (`main.tex` lines 235–570) | `Papers/arxiv_2607_19622/DeformedHomogeneous.lean` | `deformedHomogeneous`, `formalDeformedHomogeneous`, `deformedHomogeneousPoly`, `deformedHomogeneousPSeries`, `deformedHomogeneous_eq_qPochhammer_tsum`, `deformedHomogeneous_neg_eq_tsum`, `deformedHomogeneous_eq_deformedBasicHypergeom`, `differentiable_deformedHomogeneous_of_lt`, `differentiableOn_deformedHomogeneous_of_eq`, `deformedHomogeneousPSeries_radius_eq_zero_of_gt`, `deformedHomogeneous_add_one_first`, `deformedHomogeneous_add_one_second`, `jacksonDiff_iter_deformedHomogeneous_first`, `formalDeformedHomogeneous_iter_diff_first`, `jacksonDiff_iter_deformedHomogeneous_second` |
| Sections 4–5 (`main.tex` lines 572–843) | `Papers/arxiv_2607_19622/OperatorsAndPantograph.lean` | `deformedQExpOp`, `formalDeformedQExpOp`, `deformedQExpOp_zero_u`, `deformedQExpOp_cpow`, `formalDeformedQExpOp_cpow`, `pantograph_first`, `pantograph_second`, `pantograph_theorem`, `pantograph_diff_inv`, `proportionalFuncDiff`, `proportionalFuncDiff_example_one`, `partialTheta_pantograph`, `proportionalFuncDiff_cauchy` |
| Section 6 (`main.tex` lines 844–1014) | `Papers/arxiv_2607_19622/NegativeIndex.lean` | `formalDeformedHomogeneous_neg_succ_eq_sum_partialTheta`, `deformedHomogeneous_neg_succ_eq_sum_partialTheta`, `deformedHomogeneous_neg_succ_cauchy_boundary`, `qBinom_triangular_inversion`, `partialTheta_eq_sum_deformedHomogeneous_neg`, `deformedHomogeneous_neg_two`, `deformedHomogeneous_neg_three`, `deformedHomogeneous_neg_four`, `tendstoLocallyUniformly_deformedHomogeneous_neg_scaled`, `tendsto_deformedHomogeneous_neg_scaled` |
| Section 7 (`main.tex` lines 1015–1329) | `Papers/arxiv_2607_19622/Specializations.lean` | `cauchyDeformed`, `cauchyDeformed_natCast_eq_prod`, `cauchyDeformed_eq_qPochhammerInf_div`, `cauchyDeformed_neg_succ_eq_sum_rat`, `cauchy_inverse_transform`, `tendstoLocallyUniformlyOn_cauchyDeformed_neg_scaled`, `stieltjesWigert`, `stieltjesWigertClassical`, `stieltjesWigert_neg_succ_eq_sum_partialTheta`, `stieltjesWigert_inverse_transform`, `tendstoLocallyUniformly_stieltjesWigert_neg_scaled`, `extonDeformed`, `extonDeformed_neg_succ_eq_sum_partialTheta`, `extonDeformed_inverse_transform`, `tendstoLocallyUniformly_extonDeformed_neg_scaled`, `cauchyDeformed_neg_two_benchmark`, `specializations_joint_benchmark` |

---

## Statement Notes

Two minor statement discrepancies in `arXiv:2607.19622v1` (the imaginary period $2 \pi i / \ln q$ of $\alpha \mapsto q^\alpha$ in Theorem 1(2)(c) and Remark 1, and an omitted $x^{-1}$ prefactor in the intermediate display of Example 2) are documented with concrete counterexamples and sharp amended theorems in `## Formalization Notes`.
