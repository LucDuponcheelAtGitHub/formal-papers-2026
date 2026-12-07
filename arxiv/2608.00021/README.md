# Unique axiomatisation of fractional integral operators on the real line (`arXiv:2608.00021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unique axiomatisation of fractional integral operators on the real line*
- **Author(s)**: Ceren Özden, Arran Fernandez
- **Copyright**: Copyright © 2026 Ceren Özden, Arran Fernandez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00021 (`arXiv:2608.00021v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This Lean 4 formalization covers every definition, lemma, proposition, theorem, and remark in Ceren Özden and Arran Fernandez, *Unique axiomatisation of fractional integral operators on the real line* (`arXiv:2608.00021v1`, Sections 1–6), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_00021`:

1. **Function Spaces, Convolutions & Riemann–Liouville Operators (Sections 1–2)**:
   - Fréchet spaces $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$ ($1 \le p \le \infty$) and $C^k(\mathbb{R}, \mathbb{C})$ ($k \in \mathbb{N}$), Hausdorff separation and sequential completeness of $\mathcal{L}(E)$.
   - Fourier-type and Laplace-type convolutions, Riemann–Liouville kernels $h_\alpha(x) = x_+^{\alpha - 1} / \Gamma(\alpha)$ ($\alpha > 0$), semigroup identities $h_\alpha * h_\beta = h_{\alpha + \beta}$, fractional integrals $I^\alpha_0$ and $I^\alpha_{-\infty}$, Lacroix's and Liouville's formulas, and divergence of $I^\alpha_{-\infty}$ on nonzero constants.
   - Classification of continuous characters $(\mathbb{R}, +) \to (S^1, \times)$ as $\alpha \mapsto e^{i p \alpha}$ and quantization $p = 2\pi n$ when $\ell(1) = 1$.

2. **Compact Interval $[0, 1]$ (Sections 3–4, Theorem 3.1 & Theorem 4.1)**:
   - Boundedness, norm estimates $\|R_g\| \le \|g\|_{L^1}$, injectivity, and polynomial/Stone–Weierstrass commutation (Steps 1–5) for Laplace convolution operators on $C([0, 1], \mathbb{C})$ and $L^p([0, 1], \mathbb{C})$ for all $1 \le p \le \infty$.
   - Characterization of $m$-th roots of $I^1_0$ (Steps 6–7) and Cartwright–McMullen uniqueness (Theorem 3.1) under both positivity `(iii)` and weak positivity `(iii*)`, together with explicit existence/non-vacuity verification.
   - Classification without positivity (Theorem 4.1): under continuity into a metric topology weaker than the operator norm metric, every admissible family satisfies $J_\alpha = e^{2 n \pi i \alpha} I^\alpha_0$ for a unique $n \in \mathbb{Z}$.

3. **Left-Supported LF Spaces on $\mathbb{R}$ (Section 5, Theorem 5.1)**:
   - Strict inductive limit (LF) locally convex spaces $L^p_{\mathrm{loc}, +}(\mathbb{R})$ ($1 \le p \le \infty$) and $C^k_+(\mathbb{R})$ ($k \in \mathbb{N}$) of functions with left-bounded support.
   - Schwartz's integral domain theorem (Proposition 5.1), separate continuity (Proposition 5.2) and injectivity (Proposition 5.3) of causal Fourier convolution, sequential density of left-supported finite step functions (Lemma 5.1, Theorem 5.2), commutation with convolution operators from shift and $I^1_{-\infty}$ commutation (Theorem 5.3), $m$-th root characterization (Lemma 5.2, Lemma 5.3), and uniqueness of $\{I^\alpha_{-\infty}\}_{\alpha > 0}$ (Theorem 5.1, including weak positivity `(iii*)`).

4. **Left-Supported Distributions $\mathcal{D}'_+(\mathbb{R})$ (Section 6, Theorem 6.1)**:
   - Distributional Riemann–Liouville operators $I^\alpha_{-\infty} f = f * h_\alpha$ on Schwartz's convolution algebra $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$, commutation with all convolution operators, $m$-th root characterization, and uniqueness and existence of $\{I^\alpha_{-\infty}\}_{\alpha > 0}$ (Theorem 6.1).

5. **Errata & Repaired Hypotheses (Sections 5–6)**:
   - See [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean) for compiling genuine-carrier counterexamples and sharp repairs regarding: (1) use of the strict inductive limit (LF) topology in place of the incomplete/convolution-discontinuous $\{q_K\}$-subspace topology and compactly supported finite step functions in Section 5; (2) positive-measure subset formulation of Remark `(iii*)` and smooth kernel $h_{k+2} \in C^k_+(\mathbb{R})$ in Lemma 5.3; and (3) left-supported $L^1_{\mathrm{loc}}$ and nonnegative test-function $\varphi \ge 0$ hypotheses in Section 6 (Theorem 6.1).

## Module Map

- [`Papers/arxiv-2608.00021.lean`](Papers/arxiv_2608_00021/): Top-level umbrella module exporting the formalization.
- [`Papers/arxiv-2608.00021/LocallyLp.lean`](Papers/arxiv_2608_00021/LocallyLp.lean): Fréchet space structure on $L^p_{\mathrm{loc}}(\mathbb{R}, \mathbb{C})$ ($1 \le p \le \infty$).
- [`Papers/arxiv-2608.00021/Preliminaries.lean`](Papers/arxiv_2608_00021/Preliminaries.lean): Convolutions, $C^k(\mathbb{R}, \mathbb{C})$, $\mathcal{L}(E)$ topology properties, Riemann–Liouville kernels/integrals, and continuous characters $\mathbb{R} \to S^1$.
- [`Papers/arxiv-2608.00021/CompactIntervalConv.lean`](Papers/arxiv_2608_00021/CompactIntervalConv.lean): Laplace convolution operators on $C([0, 1], \mathbb{C})$ and $L^p([0, 1], \mathbb{C})$ ($1 \le p \le \infty$) and Steps 1–5.
- [`Papers/arxiv-2608.00021/CompactIntervalRoots.lean`](Papers/arxiv_2608_00021/CompactIntervalRoots.lean): $m$-th root characterization (Steps 6–7) and Cartwright–McMullen uniqueness (Theorem 3.1) under positivity `(iii)` and weak positivity `(iii*)`.
- [`Papers/arxiv-2608.00021/CompactIntervalUniqueness.lean`](Papers/arxiv_2608_00021/CompactIntervalUniqueness.lean): Classification without positivity (Theorem 4.1) and non-vacuity for all $n \in \mathbb{Z}$.
- [`Papers/arxiv-2608.00021/LeftSupportedSpaces.lean`](Papers/arxiv_2608_00021/LeftSupportedSpaces.lean): Left-supported strict inductive limit (LF) spaces $L^p_{\mathrm{loc}, +}(\mathbb{R})$ and $C^k_+(\mathbb{R})$ and continuous embeddings.
- [`Papers/arxiv-2608.00021/LeftSupportedConv.lean`](Papers/arxiv_2608_00021/LeftSupportedConv.lean): Continuous shift operators $S_\tau$, Schwartz's integral domain theorem (Proposition 5.1), and causal Fourier convolution and injectivity on $L^p_{\mathrm{loc}, +}(\mathbb{R})$.
- [`Papers/arxiv-2608.00021/LeftSupportedUniqueness.lean`](Papers/arxiv_2608_00021/LeftSupportedUniqueness.lean): Continuity of $g \mapsto R_g$ on $L^p_{\mathrm{loc}, +}(\mathbb{R})$, finite step-function density (Lemma 5.1, Theorem 5.2), and convolution on $C^k_+(\mathbb{R})$.
- [`Papers/arxiv-2608.00021/LeftSupportedOperators.lean`](Papers/arxiv_2608_00021/LeftSupportedOperators.lean): Separate continuity (Proposition 5.2) and injectivity (Proposition 5.3) on $C^k_+(\mathbb{R})$, and commutation with all convolution operators (Theorem 5.3).
- [`Papers/arxiv-2608.00021/LeftSupportedFractional.lean`](Papers/arxiv_2608_00021/LeftSupportedFractional.lean): Riemann–Liouville operators $I^\alpha_{-\infty}$, $m$-th roots (Lemma 5.2, Lemma 5.3), and uniqueness and existence on $L^p_{\mathrm{loc}, +}(\mathbb{R})$ and $C^k_+(\mathbb{R})$ (Theorem 5.1, including weak positivity `(iii*)`).
- [`Papers/arxiv-2608.00021/DistributionUniqueness.lean`](Papers/arxiv_2608_00021/DistributionUniqueness.lean): Uniqueness and existence of $\{I^\alpha_{-\infty}\}_{\alpha > 0}$ on $\mathcal{D}'_+(\mathbb{R})$ (Theorem 6.1).
- [`Papers/arxiv-2608.00021/ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean): Compiling genuine-carrier counterexamples for the compiled-source discrepancies documented in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes): Detailed statement-by-statement summary of compiled-source discrepancies, counterexamples, and repaired hypotheses.

## Formalization Notes

During formalization of Ceren Özden and Arran Fernandez, *Unique axiomatisation of fractional
integral operators on the real line* (`arXiv:2608.00021v1`), the following discrepancies were
identified in the compiled preprint (`Cartwright-McMullen_extensions.tex`) under its standing
assumptions, verified by compiling genuine-carrier counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean) and repaired sharply in the Lean 4
development:

### 1. Topology of $L^p_{\mathrm{loc}, +}(\mathbb{R})$ and $C^k_+(\mathbb{R})$, Continuity of Convolution, and Uniform Step-Function Bound (Section 5)

- **Compiled source location (`arXiv:2608.00021v1`, Section 5)**: Opening remark before
  Section 5 (`Cartwright-McMullen_extensions.tex`, line 319), Theorem 5.1
  (lines 324–346), Proposition 5.2 (lines 413–494, explicitly claiming separate
  continuity *"with respect to the locally convex topology generated by the seminorm family
  $\{q_K\}$"* on line 461), and the proof of Theorem 5.2 (lines 547–594, lines
  561–563 and 584–593).
- **Discrepancy**:
  1. Endowed with the subspace topology and uniformity generated by the compact-set seminorms
     $\{q_K\}$ inherited from $L^p_{\mathrm{loc}}(\mathbb{R})$ or $C^k(\mathbb{R})$, neither
     $L^p_{\mathrm{loc}, +}(\mathbb{R})$ nor $C^k_+(\mathbb{R})$ is complete (and hence not a
     Fréchet space): the cutoff sequence $\mathbf{1}_{[-n, \infty)}$ (respectively smooth cutoffs
     vanishing on $(-\infty, -n-1]$) is Cauchy in $\{q_K\}$ and converges in
     $L^p_{\mathrm{loc}}(\mathbb{R})$ (respectively $C^k(\mathbb{R})$) to the constant function $1$,
     which does not have left-bounded support.
  2. Under the same $\{q_K\}$-subspace topology on $E$ and $A = L^1_{\mathrm{loc}, +}(\mathbb{R})$,
     the Riemann–Liouville operator $I^1_{-\infty} = R_{h_1}$ is discontinuous
     ($f_n = \mathbf{1}_{(-n-1, -n)} \to 0$ in $\{q_K\}$ while $q_{[0, 1]}(I^1_{-\infty} f_n) = 1$,
     and shifted causal mollifiers $\varphi(\cdot + n + 2) \to 0$ in $\{q_K\}$ on $C^k_+$ while
     $(I^1_{-\infty} f_n)(0) = 1$), and $g \mapsto R_g$ is likewise discontinuous even at fixed $f_0$.
  3. In Theorem 5.2 (lines 561–563), the proof asks for a single step function $s$
     satisfying $\|f - s\|_{L^1(K)} < \varepsilon$ simultaneously for all compact sets
     $K \subseteq \mathbb{R}$, and constructs an infinite series $s = \sum_{n=1}^\infty s_n$. No
     finite step function (which has compact support) satisfies this uniform bound across all compact
     $K$ for $f = \mathbf{1}_{[0, \infty)}$, nor is an infinite series a finite linear combination
     of shift-differences $(S_{\alpha_k} - S_{b_k}) R_{h_1}$ as summed finitely in
     Theorem 5.3 (lines 607, 628).
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean))**:
  - `not_completeSpace_leftSupportedLocallyLp_subspace`,
    `not_completeSpace_leftSupportedContDiff_subspace`
  - `not_continuous_rlNegInftyLocallyLp_subspace`, `not_continuous_rlNegInftyContDiff_subspace`
  - `exists_not_continuous_convOpLocallyLp_apply_subspace`,
    `not_continuous_convOpLocallyLp_subspace`,
    `exists_not_continuous_convOpContDiff_apply_subspace`, `not_continuous_convOpContDiff_subspace`
  - `not_exists_isFiniteStepFunction_forall_compactSeminorm_lt`
- **Repaired formalization**: `LeftSupportedLocallyLp p` and `LeftSupportedContDiff k` are equipped
  with the strict inductive limit (LF) locally convex topology across fixed-threshold subspaces
  ([`LeftSupportedSpaces.lean`](Papers/arxiv_2608_00021/LeftSupportedSpaces.lean)), in which convolution and $g \mapsto R_g$
  are separately continuous (`convOpLocallyLp`, `convOpLocallyLpCLM`, `convOpContDiff`,
  `convOpContDiffCLM`) and finite step functions are sequentially dense
  (`exists_isFiniteStepFunction_compactSeminorm_sub_lt`,
  `exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp`), yielding
  Theorem 5.3 and Theorem 5.1 for all $1 \le p \le \infty$ and
  $k \in \mathbb{N}$.

### 2. Vacuity of Remark `(iii*)` and Domain of $T(h_1)$ on $C^k_+(\mathbb{R})$ (Section 5)

- **Compiled source location (`arXiv:2608.00021v1`, Section 5)**: Remark on axiom `(iii*)`
  following Theorem 5.1 (`Cartwright-McMullen_extensions.tex`, lines 358–364) and the
  proof of Lemma 5.3 (lines 675–687, line 676 taking $g = T(h_1)$).
- **Discrepancy**:
  1. Remark `(iii*)` requires $f \in E$ with $f > 0$ a.e. on $\mathbb{R}$. Because every element
     $f \in E$ ($L^p_{\mathrm{loc}, +}(\mathbb{R})$ or $C^k_+(\mathbb{R})$) vanishes on
     $(-\infty, a)$ for some $a \in \mathbb{R}$, no $f \in E$ satisfies $f > 0$ a.e. on $\mathbb{R}$.
  2. When $E = C^k_+(\mathbb{R})$ ($k \in \mathbb{N}$), the Heaviside function
     $h_1 = \mathbf{1}_{(0, \infty)}$ has a jump discontinuity at $0$ and therefore
     $h_1 \notin C^k_+(\mathbb{R})$, so $T(h_1)$ in line 676 is undefined for
     $T : C^k_+(\mathbb{R}) \to C^k_+(\mathbb{R})$.
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean))**:
  - `not_exists_leftSupportedLocallyLp_pos_ae`, `not_exists_leftSupportedContDiff_pos_ae`,
    `not_exists_leftSupportedContDiff_pos`
  - `not_exists_leftSupportedContDiff_ae_eq_rlKernel_one`
- **Repaired formalization**: Weak positivity `(iii*)` is formulated with $f \ge 0$ globally and
  strict positivity $f > 0$, $J_\alpha f > 0$ on a measurable subset $E_0 \subseteq \mathbb{R}$ of
  nonzero Lebesgue measure (`unique_fractional_integral_locallyLp_of_weakPositivity`,
  `unique_fractional_integral_contDiff_of_weakPositivity` in
  [`LeftSupportedFractional.lean`](Papers/arxiv_2608_00021/LeftSupportedFractional.lean), proved non-vacuous by
  `rlNegInftyLocallyLp_weakPositivity` and `rlNegInftyContDiff_weakPositivity`). For
  Lemma 5.3 on $C^k_+(\mathbb{R})$
  (`eq_smul_rlNegInftyContDiff_one_div_of_pow_eq`), $h_1$ is replaced by the $C^k$-smooth kernel
  $h_{k+2} \in C^k_+(\mathbb{R})$ (`rlKernelContDiffAddTwo k`) and $S = I^{k+2}_{-\infty} \circ T$,
  reducing to Lemma 5.2 at $\alpha = m(k+2) + 1$.

### 3. Distributional Support Inclusion and Test-Function Positivity in Theorem 6.1 (Section 6)

- **Compiled source location (`arXiv:2608.00021v1`, Section 6)**: Theorem 6.1, axiom `(iii)`
  (`Cartwright-McMullen_extensions.tex`, line 717) and the $\alpha = 1/m$ step in its proof
  (line 748).
- **Discrepancy**:
  1. Line 717 writes $f \in L^1_{\mathrm{loc}}(\mathbb{R}) \subset E = \mathcal{D}'_+(\mathbb{R})$
     with $f > 0$ a.e.; however $L^1_{\mathrm{loc}}(\mathbb{R}) \not\subseteq \mathcal{D}'_+(\mathbb{R})$
     (the constant function $1$ is locally integrable yet does not have left-bounded support), and
     no left-supported function satisfies $f > 0$ a.e. on $\mathbb{R}$.
  2. Line 717 states $\langle J_\alpha f, \phi \rangle > 0$ for some $\phi \in \mathcal{D}(\mathbb{R})$
     without requiring $\phi \ge 0$, and line 748 deduces from $\langle J_{1/m} f, \phi \rangle > 0$
     and $I^{1/m}_{-\infty} f \ge 0$ a.e. that $\langle I^{1/m}_{-\infty} f, \phi \rangle > 0$. Without
     $\phi \ge 0$, the twisted family $J_\alpha = e^{2 \pi i \alpha} I^\alpha_{-\infty}$ satisfies
     `(i)`, `(ii)`, `(iv)`, `(v)`, admits $f = h_1 \ge 0$ and a real test function
     $\phi = -\psi \in \mathcal{D}(\mathbb{R})$ at $\alpha = 1/2$ with
     $\langle J_{1/2} h_1, \phi \rangle > 0$ while $\langle I^{1/2}_{-\infty} h_1, \phi \rangle < 0$
     (and satisfies $\langle J_\alpha h_1, \phi_\alpha \rangle > 0$ for all $\alpha > 0$ with
     $\mathbb{C}$-valued test functions $\phi_\alpha = e^{-2\pi i \alpha} \psi$), yet
     $J_{1/2} = -I^{1/2}_{-\infty} \ne I^{1/2}_{-\infty}$.
- **Counterexamples ([`ErrataCounterexamples.lean`](Papers/arxiv_2608_00021/ErrataCounterexamples.lean))**:
  - `not_exists_dsupport_const_one_subset_Ici`
  - `not_exists_ae_zero_Iio_and_pos_ae`
  - `twistedRlDistOp`, `twistedRlDistOp_counterexample`
- **Repaired formalization**: [`DistributionUniqueness.lean`](Papers/arxiv_2608_00021/DistributionUniqueness.lean) requires
  $f \in L^1_{\mathrm{loc}}(\mathbb{R})$ with left-bounded support ($f = 0$ a.e. on $(-\infty, a)$),
  $f \ge 0$ a.e., and a nonnegative test function $\varphi \in \mathcal{D}(\mathbb{R}, \mathbb{R})$
  ($\varphi \ge 0$) in `unique_fractional_integral_leftSupported`, proved non-vacuous by
  `rlDistOp_weak_positivity` and `rlDistOp_satisfies_distrib_axioms`.
