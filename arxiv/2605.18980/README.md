# Computing Certificates in Archimedean Univariate Saturated Quadratic Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Jose Abel Castellanos-Joo and Deepak Kapur,
*Computing Certificates in Archimedean Univariate Saturated Quadratic Modules*, `arXiv:2605.18980v1`
(`main.tex`).

All formalized theorems, algorithmic specifications, worked examples, and counterexamples depend
solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
placeholders and zero external axioms. Edge-case discrepancies in the source algorithms and two
intermediate statements (Lemma 4.10 and Proposition C.5) are documented with
machine-checked counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes); all headline theorems (including Marshall's
saturation characterization and end-to-end certificate correctness `saturatedCert_mem`) hold with
their full intended conclusions. Section 5 experimental timing plots/tables (`main.tex:2185-2264`,
Maple/CVX runtime benchmarks) and Section 6 concluding prose (`main.tex:2265-2282`) contain no
mathematical theorems and are not formalized.

## Formalization Notes

All notes below concern the compiled LaTeX source `main.tex`
(`arXiv:2605.18980v1`, Jose Abel Castellanos-Joo and Deepak Kapur). Every core theorem in the
paper (including Marshall's saturation characterization and the end-to-end certificate procedure)
holds once the local edge-case hypotheses, loop bounds, and typographical slips cataloged below
are fixed; all corresponding counterexamples and adjusted formulations are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2605_18980`.

---

### 1. Verbal Description of Saturation (`main.tex:546`)

- **Source text**: `main.tex:546` colloquially describes the saturation of a quadratic module $Q$
  as the smallest intersection of all quadratic modules containing $Q$, immediately followed by
  Proposition 2.6.1 (`main.tex:550-559`), which characterizes saturation as $\mathrm{Pos}(\mathcal{S}(Q))$.
- **Note**: The intersection of all quadratic modules containing $Q$ equals $Q$ itself,
  whereas $Q = \mathrm{QM}(\{X^3\}) \subsetneq \mathrm{Pos}([0, \infty))$ is not saturated
  ($X \in \mathrm{Pos}([0, \infty)) \setminus \mathrm{QM}(\{X^3\})$).
- **Lean witness**: `Papers.arxiv_2605_18980.erratum_saturation_intersection_eq_self` and
  `Papers.arxiv_2605_18980.erratum_saturation_verbal_def` (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `quadraticModuleSaturation` in `Papers/arxiv_2605_18980/Defs.lean`
  uses Marshall's canonical definition as the intersection of all ring orderings containing $Q$,
  making Proposition 2.6.1 (`quadraticModuleSaturation_quadraticModuleClosure_eq`) exact.

### 2. Ordered-Root Quadratic Factor Lemma (Lemma 4.10, `main.tex:1630-1638, 2738-2745`)

- **Source statement**: For $a_0 \le b_i < c_1 \le c_2 < a_{i+1} \le b_k$ and odd $m_1, m_2$,
  Lemma 4.10 asserts $(X - b_i)(X - a_{i+1}) \in \mathrm{QM}(G_{\mathrm{fix}})$
  where $G_{\mathrm{fix}} = \{X - a_0, (X - b_i)(X - c_1)^{m_1}, (X - c_2)^{m_2}(X - a_{i+1}), -(X - b_k)\}$.
- **Note**: Because $c_1 \in \mathcal{S}(G_{\mathrm{fix}})$ for every choice of parameters
  satisfying the stated inequalities while $(c_1 - b_i)(c_1 - a_{i+1}) < 0$, the target polynomial
  cannot belong to $\mathrm{QM}(G_{\mathrm{fix}})$. The intended ambient module is $\mathrm{QM}(G)$
  under the gap disjointness condition $\mathcal{S}(G) \cap (b_i, a_{i+1}) = \emptyset$.
- **Lean witness**: `Papers.arxiv_2605_18980.erratum_cert_quad_factor_disproof` and joint
  non-vacuity witness `Papers.arxiv_2605_18980.erratum_cert_quad_factor_nonvacuous`
  (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `Papers.arxiv_2605_18980.quadratic_factor_ordered_roots_mem_of_disjoint`
  (`Papers/arxiv_2605_18980/QuadraticFactors.lean`) proves $(X - b_i)(X - a_{i+1}) \in \mathrm{QM}(G)$
  assuming `Disjoint (uniBasicClosedSet G) (Set.Ioo b_i a₁)`, which supplies the intended step in
  `gap_quadratic_naturalGenerator_mem` (`Papers/arxiv_2605_18980/NaturalCertificates.lean`).

### 3. Multiplicity-Lifting Proposition (Proposition C.5, `main.tex:2771-2780`)

- **Source statement**: Given $f$ with $\mathcal{S}(f) = \bigcup_{i=0}^k [c_i, d_i]$, $m$ odd, $n$
  even, and $(X - d_j)^m (X - c_{j+1})^n \mid f$, the proposition concludes
  $(X - d_j)^m (X - c_{j+1})^{n+1} \in \mathrm{QM}(f)$.
- **Note**: The proof (`main.tex:2782-2819`) requires exact endpoint root
  multiplicities $m = \mathrm{ord}_{d_j}(f)$ and $n = \mathrm{ord}_{c_{j+1}}(f)$ (which
  automatically imply $m, n > 0$ since $d_j, c_{j+1} \in \mathcal{S}(f)$ and $f \neq 0$);
  assuming only divisibility $(X - d_j)^m (X - c_{j+1})^n \mid f$ allows $n = 0$,
  $0 < n < \mathrm{ord}_{c_{j+1}}(f)$, or $m < \mathrm{ord}_{d_j}(f)$, leaving $f$ divided by the
  lower-order factors still vanishing at $c_{j+1}$ or $d_j$.
- **Lean witnesses**: `Papers.arxiv_2605_18980.erratum_raise_mult_zero_n` ($n = 0$),
  `Papers.arxiv_2605_18980.erratum_raise_mult_lt_n` ($0 < n < \mathrm{ord}_{c_{j+1}}(f)$), and
  `Papers.arxiv_2605_18980.erratum_raise_mult_lt_m` ($m < \mathrm{ord}_{d_j}(f)$)
  (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `Papers.arxiv_2605_18980.raise_even_rootMultiplicity_mem_quadraticModuleClosure`
  and `Papers.arxiv_2605_18980.raise_even_rootMultiplicity_left_mem_quadraticModuleClosure`
  (`Papers/arxiv_2605_18980/RaiseMultiplicity.lean`) enforce exact endpoint root multiplicities
  `m = f.rootMultiplicity (d j)` and `n = f.rootMultiplicity (c (j + 1))`, from which positivity of
  both endpoint multiplicities follows automatically.

### 4. Midpoint Formula Typo in Proposition 4.5 (`main.tex:1371-1372, 1380`)

- **Source statement**: Defines $p := \alpha q \cdot h$ using the differences $(c_{j+1} - d_j)/2$
  and $(c_{k+1} - d_k)/2$ as roots of $h$, rather than the midpoints $(d_j + c_{j+1})/2$ and
  $(d_k + c_{k+1})/2$ of the gaps $(d_j, c_{j+1})$ and $(d_k, c_{k+1})$.
- **Note**: When both halves of the difference lie outside the union of redundant intervals
  (for example on $[2, 4] \cup [5, 6] \cup [7, 8]$, where $(5 - 4)/2 = (7 - 6)/2 = 1/2$), $h$ is a
  global square on $\mathbb{R}$, so $f + \alpha p > 0$ on $[5, 6]$ for every $\alpha > 0$.
- **Lean witness**: `Papers.arxiv_2605_18980.erratum_remove_between_midpoint_typo`
  (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `algRemoveBetweenAlpha`, `removeBetween_alpha_exists`, and
  `removeBetween_eps_exists` (`Papers/arxiv_2605_18980/RedundantIntervals.lean`) use the true gap
  midpoints `(d j + c j1) / 2` and `(d k + c k1) / 2`.

### 5. Compactification Algorithms 1 and 2 (`main.tex:988-1058`)

- **Source text**: Algorithm 1 (`main.tex:998-1001`) sets
  $\varepsilon_1 := \max_{[-M, \max(\mathrm{bound}, M)]} f$; Algorithm 2
  (`main.tex:1043-1056`) returns $h := 0$ on constant $f > 0$ and sets
  $\varepsilon_1 := \max_{[-M, M]} f$ on nonconstant even-degree $f$.
- **Note**:
  1. In Algorithm 1, $\max_I f$ can be $\le 0$ (e.g., $f = X - 10$, $\mathrm{bound} = 0$), and
     taking $I$ ending at $\mathrm{bound}$ can place the largest real root of $\varepsilon_1 - f$ at
     `bound` itself (e.g., $f = (X+1)(X-2)(X-4)$, $\mathrm{bound} = 5$), violating strict
     positivity on $(-\infty, \mathrm{bound}]$.
  2. In Algorithm 2, returning $h = 0$ fails strict positivity of $h$ and leaves $\mathcal{S}(f \cdot 0) = \mathbb{R}$
     unbounded; on nonconstant even-degree $f$ (e.g., $f = X^4 - 4X^2 + 4$), choosing an interior
     local maximum $\varepsilon_1 = f(0) = 4$ creates an extra real root at $0$, making the
     squarefree divisor $h$ odd-degree and leaving $(4 - f)/h = X$ non-SOS and $\mathcal{S}(fh)$
     unbounded.
- **Lean witnesses**: `Papers.arxiv_2605_18980.erratum_alg1_negative_max`,
  `Papers.arxiv_2605_18980.erratum_alg1_bound_root`,
  `Papers.arxiv_2605_18980.erratum_alg2_const_zero_h`, and
  `Papers.arxiv_2605_18980.erratum_alg2_even_extra_root` (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `compactRightAux` / `compactRightAux_spec` and `compactBothAux` /
  `compactBothAux_spec` (`Papers/arxiv_2605_18980/Compactification.lean`) add an upper margin
  strictly above $\mathrm{bound}$ and choose a threshold strictly above all values of $f$ on the
  derivative root bound (returning $h = -(X^2 - R^2)$ directly when $\deg f = 0$).

### 6. Interval-Removal Algorithms 4 and 5 (`main.tex:1479-1572`)

- **Source text**: Algorithms 4 (`main.tex:1508-1509`) and 5
  (`main.tex:1557, 1567-1568`) use inverted `= \emptyset` loop
  guards (rather than `\neq \emptyset`, as required for termination) and do not recompute $h$
  after halving $\varepsilon$; additionally, Algorithm 5 loops `for i = 1 to j` (omitting $i = 0$
  when $j = 0$) and prints $c_{k+1}$ instead of $c_{j+1}$.
- **Lean witness**: `Papers.arxiv_2605_18980.erratum_alg5_loop_skips_zero`
  (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `algRemoveStrictPosBet`, `algRemoveStrictPosLeft`, and
  `algRemoveStrictPosRight` (`Papers/arxiv_2605_18980/RedundantIntervals.lean`) enforce the
  intended intersection emptiness postcondition directly, start the index loop at $0$, use
  $c_{j+1}$, and recompute the perturbed factor $h$ at the scaled parameter.

### 7. Appendix A Basic Lemma Implementations (`main.tex:2303-2436`)

- **Source text**:
  - Algorithm 6 (`main.tex:2318`) initializes
    $\varepsilon_{\mathrm{top}} := \lceil \max_{x \in S} g(x) \rceil$.
  - Algorithm 7 (`main.tex:2365, 2380`) updates $k$ via
    $\lceil \log(\mathrm{test}/(s_1 f)(x^*)) / \log(1 - \varepsilon \delta f(x^*)) \rceil$.
  - Algorithm 8 (`main.tex:2419, 2428`) sets
    $N := (1 + 1/100) \lceil \max_{L_1} (-s/g) \rceil$ and $\delta := 1 / \lceil \max_S (fg) \rceil$.
- **Note**:
  - When $\max_S g = 0$ (e.g., $S = \{0\}$, $g = X$), $\varepsilon_{\mathrm{top}} = 0$ and bisection
    returns $\varepsilon = 0$.
  - In Algorithm 7, equality $(s_1 f)(x^*)(1 - \varepsilon \delta f(x^*))^k = \mathrm{test}(x^*)$
    makes the ceiling formula return $k$ unchanged, stalling the loop (e.g., $k = 1$ with value
    $1 = \mathrm{test}$).
  - In Algorithm 8, $\max_{L_1}(-s/g) = 0$ yields $N = 0$ (leaving $s_1 = s = 0$ on $L_1$), while
    $\max_S(fg) = 0$ yields zero denominator in $\delta$ and any positive integer value $\max_S(fg)$
    gives $\delta fg = 1$ at the maximizer.
- **Lean witnesses**: `Papers.arxiv_2605_18980.erratum_alg6_zero_top`,
  `Papers.arxiv_2605_18980.erratum_alg7_log_stall`,
  `Papers.arxiv_2605_18980.erratum_alg8_N_zero`, and
  `Papers.arxiv_2605_18980.erratum_alg8_delta_bugs` (`Papers/arxiv_2605_18980/Errata.lean`).
- **Formalization repair**: `algFindEpsTop`, `algFindEps`, `algFindK`, `algBasicLemmaN`,
  `algBasicLemmaDelta`, `algBasicLemma`, and `algSOSBasicLemma`
  (`Papers/arxiv_2605_18980/BasicLemmaImpl.lean`) enforce strict lower bounds $1 \le \varepsilon_{\mathrm{top}}$,
  $0 < s_1$, and $(f g)(x) < 1/\delta$ on $S$, and determine $k$ constructively over any Archimedean
  ordered real closed field via geometric decay and `Nat.find`.

### 8. Worked-Example Arithmetic and Set Display Typos (`main.tex:1135, 1141-1148, 1340-1351, 1577, 1886`)

- **Compactification example (Section 4.2.3, `main.tex:1135, 1141-1148`)**: The displayed
  Putinar certificate $\rho_0 + \rho_2 g_2$ evaluates to $-(X - 5)$ rather than $-(X - 2)$ (adding
  $3$ to $\rho_0$ recovers $-(X - 2)$). Disproved by `erratum_example_compact_3` (`Errata.lean`);
  both identities verified in `example_compact_empty_locus` (`Examples.lean`).
- **Disjoint-interval removal example (Section 4.4, `main.tex:1340-1351`)**: The
  left-hand polynomial factors as $\frac{1}{196}(5(X^2 - 3)^2 + 44)(X + 4)(X + 3)^2 (X - 3)^4 (X - 4)$,
  so its sign is reversed from the displayed right-hand side and its basic closed set is unbounded
  $(-\infty, -4] \cup \{-3, 3\} \cup [4, \infty)$ rather than $[-4, -3] \cup [3, 4]$. Disproved by
  `erratum_example_remove_disj_3` (`Errata.lean`); the corrected identity and the repaired
  certificate via `algRemoveStrictPosBet` are proved in `example_remove_disjoint_3_repaired`
  (`Examples.lean`).
- **Left-interval removal example (Section 4.4, `main.tex:1577`)**: The locus of
  $(X+4)(X+3)(X+1)$ is $[-4, -3] \cup [-1, \infty)$ rather than $[-4, -3] \cup [1, \infty)$.
  Disproved by `erratum_example_remove_left_set` (`Errata.lean`); the repaired example with exact
  roots and $\alpha = 1 + (10 - 7\sqrt{7})/54$ is proved in `example_remove_left` (`Examples.lean`).
- **Section 4.6.1 certificate display ellipsis (`main.tex:1886`)**: The paper elides higher-order
  terms of the factor of $\sigma_2$ via `\dots`; `example_sec461_simple`
  (`Papers/arxiv_2605_18980/ComparisonExamples.lean`) verifies the exact identity
  $\sigma_2 = \sigma_{2,\mathrm{sos}} \cdot \sigma_{2,\mathrm{rest}}$ with
  $\sigma_{2,\mathrm{sos}} = (232 X^4 - 2088 X^3 - 11832 X^2 - 4408 X + 1120505)^6$.

## Source & Attribution

- **Title**: *Computing Certificates in Archimedean Univariate Saturated Quadratic Modules*
- **Author(s)**: Jose Abel Castellanos-Joo, Deepak Kapur
- **Copyright**: Copyright © 2026 Jose Abel Castellanos-Joo, Deepak Kapur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18980 (`arXiv:2605.18980v1`); arXiv cs.SC, math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **Shared univariate foundation (`PaperLib`)**:
  - [`PaperLib/Optimization/SumOfSquares/UnivariateBasicLemma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/UnivariateBasicLemma.lean):
    univariate basic closed semialgebraic sets (`Polynomial.uniBasicClosedSet`), Cauchy root bound,
    Augustin's linear-factor lemma, Averkov's lemma, univariate Putinar Positivstellensatz on
    bounded loci over Archimedean real closed fields, and Marshall's Univariate Basic Lemma
    (`Polynomial.exists_pos_bezout_of_bounded_uniBasicClosedSet`,
    `Polynomial.exists_isSumSq_bezout_of_bounded_mul`).
- **Paper barrel & core modules (`Papers.arxiv_2605_18980`)**:
  - [`Papers/arxiv_2605_18980.lean`](Papers/arxiv_2605_18980/): barrel module importing all 12
    submodules.
  - [`Defs.lean`](Papers/arxiv_2605_18980/Defs.lean): `posSet`, `posPlusSet`, `quadraticModuleSaturation`,
    `IsSaturatedQuadraticModule`, Marshall (2008) Proposition 2.6.1, `naturalGenerators`,
    `unionIcc`, `IsOrderedIntervalFamily`, `compNeg` ($X \mapsto -X$), and derivative-sign helpers.
  - [`BasicLemmaImpl.lean`](Papers/arxiv_2605_18980/BasicLemmaImpl.lean): Section 2 constructive Basic Lemma (`basicLemma_thm`,
    `sosBasicLemma_thm`), Augustin Lemma 1.5 (`augustin_lemma_1_5`), and Appendix A algorithms
    (`algFindEps`, `algFindK`, `algBasicLemma`, `algSOSBasicLemma`).
  - [`NaturalProducts.lean`](Papers/arxiv_2605_18980/NaturalProducts.lean): Augustin (2008) Theorem 1.6 (`augustin_case1`,
    `augustin_case2`, `augustin_case3`, `augustin_pos_eq_preordering_naturalGenerators`), Section 3
    product certificates in `QM(Nat(S))`, and Marshall (2005) Theorems 3.5 and 3.1(b).
  - [`PreorderingProducts.lean`](Papers/arxiv_2605_18980/PreorderingProducts.lean): Appendix B squarefree preordering
    product identity and multiplication coefficients (`preordering_squarefree_product_cert`,
    `preordering_even_pow_extraction_cert`, `preordering_mul_explicit_cert`).
  - [`Compactification.lean`](Papers/arxiv_2605_18980/Compactification.lean): Section 4.1 positive-polynomial certificates
    (`lemma_7_averkov`, `shang_prop_5_1`, `shang_certificate_posPlus`), Section 4.2 repaired
    compactification (`compactRightAux`, `compactBothAux`, `compactLeftAux`,
    `compactify_mem_quadraticModuleClosure`), and Section 4.3 coprime factor splitting
    (`factor_mem_quadraticModuleClosure`).
  - [`RedundantIntervals.lean`](Papers/arxiv_2605_18980/RedundantIntervals.lean): Section 4.4 order/one-sided sign
    preservation (`evenLiftExponent`, `removeBetween_preserves_order_and_sign`), repaired
    interval elimination (`algRemoveBetweenAlpha`, `removeBetween_alpha_exists`,
    `removeBetween_eps_exists`), and Algorithms 4–5 (`algRemoveStrictPosBet`,
    `algRemoveStrictPosLeft`, `algRemoveStrictPosRight`).
  - [`QuadraticFactors.lean`](Papers/arxiv_2605_18980/QuadraticFactors.lean): Appendix C convex splitting lemma
    (`splitting_lemma_convex_sum_sq`), crossed-root lemma (`quadratic_factor_crossed_roots_mem`),
    and repaired ordered-root quadratic factor certificate
    (`quadratic_factor_ordered_roots_mem_of_disjoint`).
  - [`RaiseMultiplicity.lean`](Papers/arxiv_2605_18980/RaiseMultiplicity.lean): Appendix C repaired multiplicity-lifting
    propositions (`raise_even_rootMultiplicity_mem_quadraticModuleClosure`,
    `raise_even_rootMultiplicity_left_mem_quadraticModuleClosure`).
  - [`NaturalCertificates.lean`](Papers/arxiv_2605_18980/NaturalCertificates.lean): Section 4.5 certificates of linear and
    quadratic natural generators (`left_linear_naturalGenerator_mem`,
    `right_linear_naturalGenerator_mem`, `gap_quadratic_naturalGenerator_mem`), empty-locus
    certificates (`empty_locus_exists_eps`, `neg_one_mem_quadraticModuleClosure_of_empty`), Marshall
    (2005) Theorem 3.2 (`marshall_isSaturated_iff_endpoint_derivative`), and end-to-end
    `saturatedCert_mem` / `saturatedCert_exists_sum`.
  - [`Examples.lean`](Papers/arxiv_2605_18980/Examples.lean): Concrete verification theorems over `ℚ[X]` and `ℝ[X]` for all
    worked examples in Sections 2.2, 3, 4.2, 4.4, and 4.5.3.
  - [`ComparisonExamples.lean`](Papers/arxiv_2605_18980/ComparisonExamples.lean): End-to-end Section 4.6.1 certificate
    pipeline (`example_sec461_simple`) and Section 4.6.2 comparison examples
    (`example_sec462_linear`, `example_sec462_quadratic`).
  - [`Errata.lean`](Papers/arxiv_2605_18980/Errata.lean): Machine-checked counterexamples and non-vacuity witnesses for the
    edge-case discrepancies in `## Formalization Notes`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 2.1 (Basic Lemma, L490–494) | `basicLemma_thm` | `BasicLemmaImpl.lean` |
| Theorem 2.2 (SOS Basic Lemma, L501–507) | `sosBasicLemma_thm` | `BasicLemmaImpl.lean` |
| Lemma 2.3 (Augustin Lemma 1.5, L519–539) | `augustin_lemma_1_5`, `augustin_lemma_1_5_explicit` | `BasicLemmaImpl.lean` |
| Theorem 2.4 (Saturation Prop 2.6.1, L550–559) | `quadraticModuleSaturation_quadraticModuleClosure_eq`, `isSaturatedQuadraticModule_quadraticModuleClosure_iff` | `Defs.lean` |
| Definition 2.5 (Natural generators, L568–587) | `naturalGenerators`, `IsOrderedIntervalFamily`, `mem_naturalGenerators_unionIcc_iff` | `Defs.lean` |
| Theorem 2.6 (Marshall Thm 3.1(b), L592–599) | `marshall_isSaturated_iff_naturalGenerators_subset` | `NaturalProducts.lean` |
| Theorem 2.7 (Marshall Thm 3.2, L606–617) | `marshall_isSaturated_iff_endpoint_derivative` | `NaturalCertificates.lean` |
| Theorem 2.8 (Augustin Thm 1.6, L626–660) | `augustin_case{1,2,3}`, `augustin_pos_eq_preordering_naturalGenerators` | `NaturalProducts.lean` |
| Example 2.9 (Section 2.2, L663–691) | `example_background_set`, `example_background_preordering_cert` | `Examples.lean` |
| Theorems 3.1 & 3.3 (Marshall Thm 3.5 & Sec 3 products, L703–822) | `mul_*_mem_quadraticModuleClosure`, `marshall_preordering_eq_quadraticModule_naturalGenerators` | `NaturalProducts.lean` |
| Example 3.5 (Section 3, L824–877) | `example_product_step{3,2,1}`, `example_product_cert` | `Examples.lean` |
| Lemma 4.1 (Averkov Lemma 7, L915–921) | `lemma_7_averkov`, `lemma_7_averkov_univariate` | `Compactification.lean` |
| Theorem 4.2 (Shang et al. Prop 5.1 & `algPutinar`, L931–942) | `shang_prop_5_1`, `shang_certificate_posPlus` | `Compactification.lean` |
| Algorithms 1–3 (Section 4.2, L988–1101) | `compactRightAux_spec`, `compactBothAux_spec`, `compactLeftAux_spec`, `compactify_mem_quadraticModuleClosure` | `Compactification.lean` |
| Section 4.2 compactification examples (L1007–1155) | `example_compact_right`, `example_compact_empty_locus` | `Examples.lean` |
| Nonnegative factor lemma (Section 4.3, L1159–1182) | `factor_mem_quadraticModuleClosure_of_bounded`, `factor_mem_quadraticModuleClosure` | `Compactification.lean` |
| Proposition 4.3 (Order/sign preservation, L1243–1284) | `evenLiftExponent`, `add_evenLift_preserves_order_and_sign`, `removeBetween_preserves_order_and_sign` | `RedundantIntervals.lean` |
| Section 4.4 disjoint-interval examples (L1286–1352) | `example_remove_disjoint_{1,2,3_repaired}` | `Examples.lean` |
| Propositions 4.5 & 4.7 (Section 4.4, L1368–1474) | `algRemoveBetweenAlpha_spec`, `removeBetween_alpha_exists`, `removeBetween_eps_exists` | `RedundantIntervals.lean` |
| Algorithms 4–5 (Section 4.4, L1479–1572) | `algRemoveStrictPosBet_spec`, `algRemoveStrictPosLeft_spec`, `algRemoveStrictPosRight_spec` | `RedundantIntervals.lean` |
| Section 4.4 left-interval example (L1574–1588) | `example_remove_left` | `Examples.lean` |
| Linear natural generators (Section 4.5.1, L1593–1611) | `left_linear_naturalGenerator_mem`, `right_linear_naturalGenerator_mem` | `NaturalCertificates.lean` |
| Lemma 4.9 (Crossed-root lemma, L1618–1626, L2620–2736) | `quadratic_factor_crossed_roots_mem` | `QuadraticFactors.lean` |
| Lemma 4.10 (Ordered-root lemma, L1630–1638, L2738–2769) | `quadratic_factor_ordered_roots_mem_of_disjoint` | `QuadraticFactors.lean` |
| Quadratic natural generator (Section 4.5.2, L1613–1681) | `gap_quadratic_naturalGenerator_mem` | `NaturalCertificates.lean` |
| Proposition 4.11 & `-1 ∈ QM(G)` (Section 4.5.3, L1683–1734) | `empty_locus_exists_eps`, `neg_one_mem_quadraticModuleClosure_of_empty` | `NaturalCertificates.lean` |
| Empty-locus examples (Section 4.5.3, L1736–1795) | `example_neg_one_1`, `example_neg_one_2` | `Examples.lean` |
| End-to-end `algSaturatedCert` (Sections 3 & 4.5) | `saturatedCert_mem`, `saturatedCert_exists_sum` | `NaturalCertificates.lean` |
| Section 4.6.1 & 4.6.2 examples (L1800–2119) | `example_sec461_simple`, `example_sec462_{linear,quadratic}` | `ComparisonExamples.lean` |
| Appendix A Algorithms 6–9 (L2303–2466) | `algFindEps_spec`, `algFindK_spec`, `algBasicLemma_spec`, `algSOSBasicLemma_spec` | `BasicLemmaImpl.lean` |
| Appendix B Proposition B.1 & Corollary B.3 (L2475–2512) | `preordering_squarefree_product_cert`, `preordering_even_pow_extraction_cert`, `preordering_mul_explicit_cert` | `PreorderingProducts.lean` |
| Appendix C Lemma C.1 (L2517–2618) | `splitting_lemma_convex_sum_sq` | `QuadraticFactors.lean` |
| Appendix C Proposition C.5 (L2771–2819) | `raise_even_rootMultiplicity_mem_quadraticModuleClosure`, `raise_even_rootMultiplicity_left_mem_quadraticModuleClosure` | `RaiseMultiplicity.lean` |

## Verification

- `lake build` and
  `lake build --no-ansi -q PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2605_18980`
- `lake exe axioms --module Papers.arxiv_2605_18980` (`[propext, Classical.choice, Quot.sound]`)
